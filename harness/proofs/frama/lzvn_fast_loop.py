#!/usr/bin/env python3
"""Shipping LZVN fast encoder loop.

emit and emit_literal are declared with the CBMC contracts their bridged
proofs (lzvn_match.py, lzvn_literal.py) establish; the match finder, skip
step and store8 keep hand-written contracts. The wrapper
proof_fast_impl_cbmc_contract proves the CBMC contract callers replace
lzvn_encode_fast_impl with.
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl


import re

TRANSFORMED = {
    'lzvn_encode_fast_impl': 'its LZVN_PROOF contract block is removed (generate() asserts it holds only LZVN_* clauses) '
                             'and the empty-template __asm__ register barrier on prime is removed (asserted verbatim; it emits no instruction)',
}


def generate(source, internal, header):
    m = re.search(r'#define LZVN_ENCODE_MIN_DST_SIZE \(\(size_t\)(\d+)\)', internal)
    assert m, 'LZVN_ENCODE_MIN_DST_SIZE'
    min_dst = m.group(1)
    assert re.search(r'#define LZVN_ENCODE_MAX_DISTANCE\s*\\\s*0xffff', header), 'shipping distance limit changed'

    start = source.index('LZVN_INLINE size_t lzvn_encode_fast_impl(')
    end = source.index('// One instantiation per hashed length and mode', start)
    body = source[start:end]
    blocks = re.findall(r'#ifdef LZVN_PROOF\n(.*?)#endif\n', body, flags=re.DOTALL)
    assert len(blocks) == 1, 'one LZVN_PROOF block expected'
    cbmc_acsl.parse_clauses(blocks[0])  # asserts it holds clause macros only
    body = re.sub(r'#ifdef LZVN_PROOF\n.*?#endif\n', '', body, flags=re.DOTALL)
    asm = '''#if defined(__GNUC__) || defined(__clang__)
  __asm__("" : "+r"(prime)); // opaque, so it stays in a register
#endif'''
    assert body.count(asm) == 1
    body = body.replace(asm, '')
    stride = '  const lzvn_offset max_stride = max_step > probed ? max_step : probed;'
    assert body.count(stride) == 1
    body = body.replace(stride, stride + r'''
  /*@ assert 1 <= probed <= 2; */
  /*@ assert 1 <= max_stride <= 64; */''', 1)
    match_end = '    anchor = mpos + len;'
    assert body.count(match_end) == 1
    body = body.replace(match_end, match_end + r'''
    /*@ assert ip + 4 <= anchor <= src_end - 8; */''', 1)
    no_match = '    if (len == 0) {'
    assert body.count(no_match) == 1
    body = body.replace(no_match, no_match + '\n      /*@ ghost const lzvn_offset before_step = ip; */', 1)
    branch_end = '      continue;'
    assert body.count(branch_end) == 1
    body = body.replace(branch_end, r'''      /*@ assert ip > before_step; */
      continue;''', 1)
    loop = '  while (ip < ilimit) {'
    assert body.count(loop) == 1
    body = body.replace(loop, r'''
  /*@ loop invariant 0 <= anchor <= src_end;
      loop invariant 1 <= ip <= src_end + 64;
      loop invariant anchor <= ip;
      loop invariant rep <= anchor;
      loop invariant \base_addr(q) == \base_addr(dst);
      loop invariant dst <= q <= q1;
      loop assigns q,anchor,ip,rep,dst[0 .. dst_size-1],
                   table[0 .. ((size_t)1 << hash_bits)-1],
                   ltable[0 .. (long_table ? ((size_t)1 << hash_bits) : 0)-1];
      loop variant src_end + 64 - ip;
  */
''' + loop, 1)
    body = body.replace('LZVN_INLINE size_t lzvn_encode_fast_impl(', r'''
/*@ requires 0 <= dst_size <= PTRDIFF_MAX;
    requires \object_pointer(src) && \object_pointer(dst);
    requires \base_addr(src) != \base_addr(dst);
    requires 10 <= hash_bits <= 16;
    requires 4 <= min_match <= (long_table || lazy ? 6 : 8);
    requires 1 <= skip_shift <= 31;
    requires 1 <= max_step <= 64;
    requires long_table == 0 || long_table == 1;
    requires lazy == 0 || lazy == 1;
    requires \valid_read(src + (0 .. src_size-1));
    requires \valid(dst + (0 .. dst_size-1));
    requires \valid(table + (0 .. ((size_t)1 << hash_bits)-1));
    requires long_table != 0 ==> \valid(ltable + (0 .. ((size_t)1 << hash_bits)-1));
    requires \separated(src + (0 .. src_size-1),
                        dst + (0 .. dst_size-1),
                        table + (0 .. ((size_t)1 << hash_bits)-1));
    requires long_table != 0 ==>
      \separated(src + (0 .. src_size-1), dst + (0 .. dst_size-1),
                 table + (0 .. ((size_t)1 << hash_bits)-1),
                 ltable + (0 .. ((size_t)1 << hash_bits)-1));
    assigns dst[0 .. dst_size-1],table[0 .. ((size_t)1 << hash_bits)-1],
            ltable[0 .. (long_table ? ((size_t)1 << hash_bits) : 0)-1];
    ensures \result <= dst_size;
*/
LZVN_INLINE size_t lzvn_encode_fast_impl(''', 1)
    return (r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
#define LZFSE_INLINE static
#define LZVN_INLINE static
#define LZVN_ENCODE_MIN_DST_SIZE ''' + min_dst + r'''
#define LZVN_ENCODE_MAX_DISTANCE 65535
''' + cbmc_acsl.proof_max_object() + r'''#define LZVN_ZOPT_BLOCK_SIZE 65536
#define CRUSHLZFSE_FAST_PRIME 0xCF1BBCDCB7A56463ULL
typedef int64_t lzvn_offset;
/*@ requires 0 <= anchor <= ip <= 65600;
    requires 1 <= skip_shift <= 31;
    requires 1 <= probed <= 2;
    requires probed <= max_stride <= 64;
    assigns \nothing;
    ensures 1 <= \result <= max_stride;
*/
lzvn_offset lzvn_fast_skip_step(lzvn_offset ip,lzvn_offset anchor,
  int skip_shift,int probed,lzvn_offset max_stride);
/*@ requires 0 <= anchor <= ip < ilimit;
    requires ilimit == src_end-16;
    requires src_end <= 65536;
    requires rep <= anchor;
    requires 4 <= min_match <= (long_table || lazy ? 6 : 8);
    requires 10 <= hash_bits <= 16;
    requires long_table == 0 || long_table == 1;
    requires lazy == 0 || lazy == 1;
    requires \valid_read(src + (0 .. src_end-1));
    requires \valid(table + (0 .. ((size_t)1 << hash_bits)-1));
    requires long_table != 0 ==> \valid(ltable + (0 .. ((size_t)1 << hash_bits)-1));
    requires \valid(mpos_out) && \valid(mref_out);
    assigns table[0 .. ((size_t)1 << hash_bits)-1],
            ltable[0 .. (long_table ? ((size_t)1 << hash_bits) : 0)-1],*mpos_out,*mref_out;
    ensures \result == 0 ||
      (anchor <= *mpos_out <= ip+1 && 0 <= *mref_out < *mpos_out &&
       1 <= *mpos_out-*mref_out <= 65535 &&
       ip+4 <= *mpos_out+\result <= src_end-8 && \result >= 4);
*/
uint32_t crushlzfse_fast_find(const uint8_t *src,lzvn_offset src_end,
  lzvn_offset ilimit,lzvn_offset ip,lzvn_offset anchor,uint32_t rep,
  int min_match,int hash_bits,uint64_t prime,uint16_t *table,
  uint16_t *ltable,int long_table,int lazy,lzvn_offset *mpos_out,
  lzvn_offset *mref_out);
/*@ requires 0 <= mpos && mpos+4 <= end;
    requires \valid_read(src + (mpos+2 .. mpos+9));
    requires \valid_read(src + (end-2 .. end+6));
    requires \valid_read(src + (end-1 .. end+6));
    requires 4 <= min_match <= 8;
    requires 10 <= hash_bits <= 16;
    requires \valid(table + (0 .. ((size_t)1 << hash_bits)-1));
    requires long_table != 0 ==> \valid(ltable + (0 .. ((size_t)1 << hash_bits)-1));
    assigns table[0 .. ((size_t)1 << hash_bits)-1],
            ltable[0 .. (long_table ? ((size_t)1 << hash_bits) : 0)-1];
*/
void crushlzfse_fast_index_match(const uint8_t *src,lzvn_offset mpos,
  lzvn_offset end,int min_match,int hash_bits,uint64_t prime,
  uint16_t *table,uint16_t *ltable,int long_table);
''' + cbmc_acsl.declaration(
        'unsigned char *emit(const unsigned char *p, unsigned char *q, unsigned char *q1, size_t L, size_t M, size_t D, size_t D_prev)',
        cbmc_acsl.function_clauses(source, 'emit'))
      + cbmc_acsl.declaration(
        'unsigned char *emit_literal(const unsigned char *p, unsigned char *q, unsigned char *q1, size_t L)',
        cbmc_acsl.function_clauses(source, 'emit_literal')) + r'''
/*@ requires \valid(q + (0 .. 7)); assigns q[0 .. 7]; */
void store8(uint8_t *q,uint64_t value);
''' + body + cbmc_acsl.bridge(
        'proof_fast_impl_cbmc_contract',
        'size_t proof_fast_impl_cbmc_contract(unsigned char *dst, size_t dst_size, const unsigned char *src, size_t src_size, int hash_bits, int min_match, int skip_shift, int max_step, int long_table, int lazy, uint16_t *table, uint16_t *ltable)',
        'return lzvn_encode_fast_impl(dst, dst_size, src, src_size, hash_bits, min_match, skip_shift, max_step, long_table, lazy, table, ltable);',
        cbmc_acsl.function_clauses(source, 'lzvn_encode_fast_impl'),
        extra=['cbmc_object_size: dst_size<=PTRDIFF_MAX']))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    source = (csrc / 'lzvn_encode_base.c').read_text()
    internal = (csrc / 'lzfse_internal.h').read_text()
    header = (csrc / 'lzvn_encode_base.h').read_text()
    output = root / 'harness/build/proofs-frama-lzvn-fast-loop'
    output.mkdir(parents=True, exist_ok=True)
    verify('fast_loop', generate(source, internal, header), output,
           ['lzvn_encode_fast_impl', 'proof_fast_impl_cbmc_contract'], 20,
           split=False, harness_functions=['proof_fast_impl_cbmc_contract'],
           transformed=TRANSFORMED)
    if args.mutants:
        old = 'ip += lzvn_fast_skip_step(ip, anchor, skip_shift, probed, max_stride);'
        assert source.count(old) == 1
        generated = generate(source, internal, header)
        assert generated.count(old) == 1
        verify('fast_no_progress', generated.replace(old, 'ip += 0;'),
               output, ['lzvn_encode_fast_impl'], 10, False,
               split=False, timeout=5, parallelism=2)


if __name__ == '__main__':
    main()
