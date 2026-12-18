#!/usr/bin/env python3
"""Shipping LZFSE lazy encoder loop under explicit search/emitter contracts."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import re
import lzfse_fast_emit


# Proves shift_right_8: Bit-Shift rewrites a constant shift as a division.
BITSHIFT = ('-wp-auto', 'wp:bitshift')


def generate(source):
    start = source.index('LZFSE_INLINE int crushlzfse_encode_base_lazy_hw(')
    end = source.index('// One instantiation per width in the level table', start)
    body = source[start:end]
    body = body.replace('#endif\n', '', 1)

    loop_entry = '  while (ip < ilimit) {'
    assert body.count(loop_entry) == 1
    body = body.replace(loop_entry, loop_entry + '\n    //@ ghost lzfse_offset loop_entry_ip = ip;', 1)

    no_match = '    if (ml == 0) {'
    assert body.count(no_match) == 1
    body = body.replace(no_match, no_match + r'''
      /*@ assert 0 <= ip - anchor <= 65536; */''', 1)
    branch_end = '      continue;'
    assert body.count(branch_end) == 1
    body = body.replace(branch_end, r'''      /*@ assert ip > loop_entry_ip; */
      continue;''', 1)

    inner_lookahead = '    for (int step = 1; step <= lookahead && ip + 1 < ilimit;) {'
    assert body.count(inner_lookahead) == 1
    body = body.replace(inner_lookahead, r'''
    /*@ loop invariant 1 <= step <= lookahead + 1;
        loop invariant \at(ip, LoopEntry) <= ip < ilimit;
        loop invariant loop_entry_ip <= start <= ip + 1;
        loop invariant anchor <= start;
        loop invariant 0 <= ref < start;
        loop invariant 4 <= ml;
        loop invariant start + ml <= s->src_end - 8;
        loop assigns step, ip, ml, start, ref,
                     hist_pos[0 .. (((1<< (32 - hash_shift))*hash_width)-1)],
                     hist_tag[0 .. (((1<< (32 - hash_shift))*hash_width) + 16 - 1)],
                     hist_cursor[0 .. ((1<< (32 - hash_shift))-1)];
        loop variant ilimit - ip;
    */
''' + inner_lookahead, 1)

    inner_back = '    while (start > anchor && ref > 0 && src[start - 1] == src[ref - 1]) { start--; ref--; ml++; }'
    assert body.count(inner_back) == 1
    body = body.replace(inner_back, r'''
    /*@ loop invariant anchor <= start;
        loop invariant start <= \at(start, LoopEntry);
        loop invariant 4 <= ml;
        loop invariant 0 <= ref;
        loop invariant loop_entry_ip + 4 <= start + ml;
        loop invariant start - ref == \at(start - ref, LoopEntry);
        loop invariant start + ml == \at(start + ml, LoopEntry);
        loop assigns start, ref, ml;
        loop variant start - anchor;
    */
''' + inner_back, 1)

    inner_insert = '    for (lzfse_offset p = ip + 1; p < lim; p++)'
    assert body.count(inner_insert) == 1
    body = body.replace(inner_insert, r'''
    /*@ loop invariant ip + 1 <= p;
        loop invariant p <= lim || p == ip + 1;
        loop invariant 0 <= p <= s->src_end;
        loop assigns p,
                     hist_pos[0 .. (((1<< (32 - hash_shift))*hash_width)-1)],
                     hist_tag[0 .. (((1<< (32 - hash_shift))*hash_width) + 16 - 1)],
                     hist_cursor[0 .. ((1<< (32 - hash_shift))-1)];
        loop variant (lim > p ? lim - p : 0);
    */
''' + inner_insert, 1)

    loop = '  while (ip < ilimit) {'
    assert body.count(loop) == 1
    before_emit = '    rep = (uint32_t)(start - ref);'
    assert body.count(before_emit) == 1
    body = body.replace(before_emit, r'''
    /*@ assert 4 <= ml; */
    /*@ assert start + ml <= s->src_end - 8; */
    /*@ assert start + 16 <= s->src_end; */
''' + before_emit, 1)

    body = body.replace(loop, r'''
  /*@ loop invariant \valid(s);
      loop invariant SRC_OK(s);
      loop invariant DST_OK(s);
      loop invariant AUX_OK(s);
      loop invariant BLOCK_COUNTS(s);
      loop invariant BLOCK_VALUES(s);
      loop invariant DST_IN_RANGE(s);
      loop invariant 0 <= s->src_literal <= s->src_end;
      loop invariant 1 <= ip <= s->src_end + 300;
      loop invariant s->src_literal <= ip;
      loop invariant rep <= s->src_literal;
      loop assigns ip, rep, s->src_literal, s->dst, s->src_encode_i, s->src_encode_end,
                   s->n_matches, s->n_literals,
                   s->l_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->m_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1],
                   s->d_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->literals[0 .. LZFSE_LITERALS_PER_BLOCK - 1],
                   s->dst_begin[0 .. DST_LEN(s) - 1], s->lmd_stats[0 .. LZFSE_LMD_STATS_WORDS - 1],
                   hist_pos[0 .. (((1<< (32 - hash_shift))*hash_width)-1)],
                   hist_tag[0 .. (((1<< (32 - hash_shift))*hash_width) + 16 - 1)],
                   hist_cursor[0 .. ((1<< (32 - hash_shift))-1)];
      loop variant s->src_end + 300 - ip;
  */
''' + loop, 1)

    body = body.replace('LZFSE_INLINE int crushlzfse_encode_base_lazy_hw(', r'''
/*@ lemma shift_right_8: \forall integer x; 0 <= x <= 65536 ==> (x >> 8) == x / 256; */

/*@ requires \valid(s);
    requires SRC_OK(s) && DST_OK(s) && AUX_OK(s) && BLOCK_OK(s) && DST_IN_RANGE(s);
    requires s->src_end <= 65536;
    requires s->src_literal <= s->src_encode_i <= s->src_end;
    requires 10 <= hash_bits <= 16;
    requires 1 <= hash_width <= 32;
    requires 0 <= lookahead <= 2;
    requires s->src_end == 0 ==> s->src == \null || \object_pointer(s->src);
    requires \valid(hist_pos + (0 .. (((1<<hash_bits)*hash_width)-1)));
    requires \valid(hist_tag + (0 .. (((1<<hash_bits)*hash_width) + 16 - 1)));
    requires \valid(hist_cursor + (0 .. ((1<<hash_bits)-1)));
    requires \separated(s, hist_pos + (0 .. (((1<<hash_bits)*hash_width)-1)));
    requires \separated(s, hist_tag + (0 .. (((1<<hash_bits)*hash_width) + 16 - 1)));
    requires \separated(s, hist_cursor + (0 .. ((1<<hash_bits)-1)));
    assigns s->src_encode_i, s->src_literal, s->dst, s->src_encode_i, s->src_encode_end,
            s->n_matches, s->n_literals,
            s->l_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->m_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1],
            s->d_values[0 .. LZFSE_MATCHES_PER_BLOCK - 1], s->literals[0 .. LZFSE_LITERALS_PER_BLOCK - 1],
            s->dst_begin[0 .. DST_LEN(s) - 1], s->lmd_stats[0 .. LZFSE_LMD_STATS_WORDS - 1],
            hist_pos[0 .. (((1<<hash_bits)*hash_width)-1)],
            hist_tag[0 .. (((1<<hash_bits)*hash_width) + 16 - 1)],
            hist_cursor[0 .. ((1<<hash_bits)-1)];
    ensures \result == 0 || \result == -2;
    ensures 0 <= s->src_literal <= s->src_end;
    ensures DST_IN_RANGE(s);
    ensures BLOCK_OK(s);
*/
LZFSE_INLINE int crushlzfse_encode_base_lazy_hw(''', 1)

    return r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
''' + lzfse_fast_emit.HEADER.replace('#define LZFSE_INLINE static inline', '#define LZFSE_INLINE static') + r'''

/*@ requires \valid_read(ptr + (0 .. 3));
    assigns \nothing;
*/
uint32_t load4(const uint8_t *ptr);

/*@ requires \valid_read(ref_ptr + (0 .. max_len + 7));
    requires \valid_read(cur_ptr + (0 .. max_len + 7));
    assigns \nothing;
    ensures 4 <= \result <= max_len;
*/
uint32_t match_extend(const uint8_t *ref_ptr, const uint8_t *cur_ptr,
                      uint32_t min_len, uint32_t max_len);

/*@ requires 0 <= pos < src_end - 16;
    requires \valid_read(src + (0 .. src_end - 1));
    requires \valid(hist_pos + (0 .. (((1<< (32 - hash_shift))*hash_width)-1)));
    requires \valid(hist_tag + (0 .. (((1<< (32 - hash_shift))*hash_width) + 16 - 1)));
    requires \valid(hist_cursor + (0 .. ((1<< (32 - hash_shift))-1)));
    requires \valid(ref);
    assigns hist_pos[0 .. (((1<< (32 - hash_shift))*hash_width)-1)],
            hist_tag[0 .. (((1<< (32 - hash_shift))*hash_width) + 16 - 1)],
            hist_cursor[0 .. ((1<< (32 - hash_shift))-1)],
            *ref;
    ensures \result == 0 || (\result >= 4 && 0 <= *ref < pos && \result <= src_end - pos - 8);
*/
uint32_t crushlzfse_lazy_search(const uint8_t *src, lzfse_offset pos, lzfse_offset src_end,
                                int hash_shift, int hash_width, int32_t *hist_pos,
                                uint8_t *hist_tag, uint16_t *hist_cursor, lzfse_offset *ref);

/*@ assigns \nothing;
    ensures \result >= 0;
*/
uint32_t crushlzfse_lazy_score(uint32_t len, uint32_t dist, uint32_t rep);

/*@ requires 0 <= pos < 65536;
    requires \valid(hist_pos + (0 .. (((1<< (32 - hash_shift))*hash_width)-1)));
    requires \valid(hist_tag + (0 .. (((1<< (32 - hash_shift))*hash_width) + 16 - 1)));
    requires \valid(hist_cursor + (0 .. ((1<< (32 - hash_shift))-1)));
    assigns hist_pos[0 .. (((1<< (32 - hash_shift))*hash_width)-1)],
            hist_tag[0 .. (((1<< (32 - hash_shift))*hash_width) + 16 - 1)],
            hist_cursor[0 .. ((1<< (32 - hash_shift))-1)];
*/
void crushlzfse_lazy_insert(const uint8_t *src, lzfse_offset pos, int hash_shift, int hash_width,
                            int32_t *hist_pos, uint8_t *hist_tag, uint16_t *hist_cursor);

''' + lzfse_fast_emit.CONTRACT + r'''
int crushlzfse_fast_emit(lzfse_encoder_state *s, lzfse_offset anchor, lzfse_offset mpos,
                         uint32_t len, uint32_t d);
''' + body


# The callee contracts frame s->dst without a from clause (lzfse_fast_emit.py).
WARNINGS = [
    r"\[wp:pedantic-assigns\] [^\n]+:\d+: Warning: \n"
    r"  No \\from specification for assigned pointer 's->dst'\.\n"
    r"  Callers assumptions might be imprecise\."
]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--trial-mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzfse_encode_base.c').read_text()
    output = root / 'harness/build/proofs-frama-lzfse-lazy-loop'
    output.mkdir(parents=True, exist_ok=True)
    verify('lazy_loop', generate(source), output, ['crushlzfse_encode_base_lazy_hw'], 20,
           split=False, timeout=60, extra_args=BITSHIFT, allowed_warnings=WARNINGS)
    if args.trial_mutants:
        old = 'ip += ((ip - anchor) >> 8) + 1;'
        emit = 'if (crushlzfse_fast_emit(s, anchor, start, ml, rep) != LZFSE_STATUS_OK) goto fail;'
        generated = generate(source)
        assert generated.count(old) == 1 and generated.count(emit) == 1
        mutants = {
            'lazy_no_progress': generated.replace(old, ';'),
            'lazy_emit_status_ignored': generated.replace(emit, 'crushlzfse_fast_emit(s, anchor, start, ml, rep);'),
            'lazy_corrupt_block': generated.replace(emit, emit + ' s->n_literals = LZFSE_LITERALS_PER_BLOCK;'),
            'lazy_corrupt_value': generated.replace(emit, emit + ' s->m_values[0] = 2360;'),
            'lazy_corrupt_dst': generated.replace(emit, emit + ' s->dst = s->dst_end + 1;'),
        }
        for name, text in mutants.items():
            verify(name, text, output, ['crushlzfse_encode_base_lazy_hw'], 10, False,
                   split=False, timeout=5, parallelism=2, extra_args=BITSHIFT, allowed_warnings=WARNINGS)


if __name__ == '__main__':
    main()
