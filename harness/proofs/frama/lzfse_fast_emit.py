#!/usr/bin/env python3
"""Shipping crushlzfse_fast_emit against the stub the fast and lazy loops use.

Proves the body in a state model with the block arrays: the fast path's
writes stay inside l_values, m_values, d_values and literals, its reads stay
inside [anchor, mpos + 16) of the source, both paths keep the block
invariant (LZFSE_ENCODE_BLOCK_OK at every index), and both meet the loop
scripts' stub (status OK or DST_FULL, src_literal at mpos + len on OK and
within the source). copy16 and lzfse_backend_match are contracts, the
latter as its CBMC contract states it.

Beyond the loop scripts' stub this proof requires the block invariant,
d within the LZFSE window, and s->src readable and separate from s. The
body casts mpos - anchor to uint32_t, so it also requires that it fits.
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify

HEADER = r'''
#include <stdint.h>
#include <stddef.h>
#define LZFSE_INLINE static inline
#define LZFSE_STATUS_OK 0
#define LZFSE_STATUS_DST_FULL -2
#define LZFSE_MATCHES_PER_BLOCK 10000
#define LZFSE_LITERALS_PER_BLOCK (4 * LZFSE_MATCHES_PER_BLOCK)
#define LZFSE_ENCODE_MAX_L_VALUE 315
#define LZFSE_ENCODE_MAX_M_VALUE 2359
typedef int64_t lzfse_offset;

/* The fields crushlzfse_fast_emit and lzfse_backend_match touch. */
typedef struct {
  const uint8_t *src;
  lzfse_offset src_end;
  lzfse_offset src_literal;
  uint8_t *dst;
  uint8_t *dst_begin;
  uint8_t *dst_end;
  uint32_t n_matches;
  uint32_t n_literals;
  uint32_t l_values[LZFSE_MATCHES_PER_BLOCK];
  uint32_t m_values[LZFSE_MATCHES_PER_BLOCK];
  uint32_t d_values[LZFSE_MATCHES_PER_BLOCK];
  uint8_t literals[LZFSE_LITERALS_PER_BLOCK];
} lzfse_encoder_state;

typedef struct {
  lzfse_offset pos;
  lzfse_offset ref;
  uint32_t length;
} lzfse_match;

/* Two 8-byte loads, then two 8-byte stores; declared on bytes, as every
   call here passes uint8_t pointers. */
/*@ requires \valid(dst + (0 .. 15)) && \valid_read(src + (0 .. 15));
    assigns dst[0 .. 15];
*/
void copy16(uint8_t *dst, const uint8_t *src);

/* The block invariant LZFSE_ENCODE_BLOCK_OK states at one index. */
/*@ predicate BLOCK_OK(lzfse_encoder_state *s) =
      s->n_matches <= LZFSE_MATCHES_PER_BLOCK && s->n_literals <= LZFSE_LITERALS_PER_BLOCK - 16 &&
      \forall integer i; 0 <= i < s->n_matches ==>
        s->l_values[i] <= LZFSE_ENCODE_MAX_L_VALUE && s->m_values[i] <= LZFSE_ENCODE_MAX_M_VALUE &&
        s->d_values[i] <= 262139;
*/

/* lzfse_backend_match's CBMC contract: it may flush and refill the block,
   and keeps the buffer fields (LZFSE_ENCODE_KEEPS_BUFFERS). */
/*@ requires \valid(s) && \valid_read(match);
    requires s->dst_begin <= s->dst <= s->dst_end;
    requires 0 <= s->src_literal <= match->pos;
    requires match->pos + (lzfse_offset)match->length <= s->src_end;
    requires match->pos - 262139 <= match->ref < match->pos && 0 <= match->ref;
    requires BLOCK_OK(s);
    assigns s->dst, s->src_literal, s->n_matches, s->n_literals,
            s->l_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->m_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1],
            s->d_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->literals[0 .. LZFSE_LITERALS_PER_BLOCK - 1];
    ensures \result == 0 || \result == -2;
    ensures s->dst_begin <= s->dst <= s->dst_end;
    ensures \result == 0 ==> s->src_literal == match->pos + (lzfse_offset)match->length;
    ensures \result != 0 ==> s->src_literal == \old(s->src_literal);
    ensures BLOCK_OK(s);
*/
int lzfse_backend_match(lzfse_encoder_state *s, const lzfse_match *match);
'''

CONTRACT = r'''
/*@ requires \valid(s);
    requires 0 <= anchor <= mpos && anchor == s->src_literal;
    requires mpos - anchor <= 0xffffffff;
    requires len >= 4 && mpos + len <= s->src_end - 8;
    requires 1 <= d <= mpos && d <= 262139;
    requires s->dst_begin <= s->dst <= s->dst_end;
    requires BLOCK_OK(s);
    requires \object_pointer(s->src) && \valid_read(s->src + (anchor .. mpos + 15));
    requires \separated(s, s->src + (anchor .. mpos + 15));
    assigns s->src_literal, s->dst, s->n_matches, s->n_literals,
            s->l_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->m_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1],
            s->d_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->literals[0 .. LZFSE_LITERALS_PER_BLOCK - 1];
    ensures \result == 0 || \result == -2;
    ensures \result == 0 ==> s->src_literal == mpos + len;
    ensures 0 <= s->src_literal <= s->src_end;
    ensures s->dst_begin <= s->dst <= s->dst_end;
    ensures BLOCK_OK(s);
*/
'''

REWRITES = [
    ('    for (uint32_t i = 16; i < L; i += 16) copy16(dst + i, lit + i);\n',
     '''    /*@ loop invariant 16 <= i <= L + 16 && i % 16 == 0;
        loop assigns i, s->literals[0 .. LZFSE_LITERALS_PER_BLOCK - 1];
        loop variant L + 16 - i;
    */
    for (uint32_t i = 16; i < L; i += 16) copy16(dst + i, lit + i);
'''),
]


def generate(source, mutant=None):
    start = source.index('LZFSE_INLINE int crushlzfse_fast_emit(')
    body = source[start:source.index('\n}\n', start) + 3]
    for old, new in REWRITES:
        assert body.count(old) == 1, old
        body = body.replace(old, new)
    if mutant == 'literal_room':
        body = body.replace('nl + L + 16 <= LZFSE_LITERALS_PER_BLOCK', 'nl + L <= LZFSE_LITERALS_PER_BLOCK')
    if mutant == 'match_room':
        body = body.replace('n + 1 + 8 <= LZFSE_MATCHES_PER_BLOCK', 'n <= LZFSE_MATCHES_PER_BLOCK')
    if mutant == 'l_max':
        body = body.replace('if (L <= LZFSE_ENCODE_MAX_L_VALUE && ', 'if (')
    if mutant == 'src_literal':
        body = body.replace('s->src_literal = mpos + len;', 's->src_literal = mpos;')
    return HEADER + CONTRACT + body


FUNCTIONS = ['crushlzfse_fast_emit']
# lzfse_backend_match's contract frames s->dst without a from clause.
WARNINGS = [
    r"\[wp:pedantic-assigns\] [^\n]+:\d+: Warning: \n"
    r"  No \\from specification for assigned pointer 's->dst'\.\n"
    r"  Callers assumptions might be imprecise\."
]
TRANSFORMED = {'crushlzfse_fast_emit': 'LZFSE_INLINE defined as static inline'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzfse_encode_base.c').read_text()
    output = root / 'harness/build/proofs-frama-lzfse-fast-emit'
    output.mkdir(parents=True, exist_ok=True)
    verify('lzfse_fast_emit', generate(source), output, FUNCTIONS, 10, split=True,
           transformed=TRANSFORMED, allowed_warnings=WARNINGS)
    if args.mutants:
        for m in ('literal_room', 'match_room', 'l_max', 'src_literal'):
            verify('lzfse_fast_emit_' + m, generate(source, m), output, FUNCTIONS, 5, False,
                   split=True, transformed=TRANSFORMED, allowed_warnings=WARNINGS)


if __name__ == '__main__':
    main()
