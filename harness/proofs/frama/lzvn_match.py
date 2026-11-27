#!/usr/bin/env python3
"""Shipping match emitter. Callee contracts are translated from the CBMC
contracts their targets enforce (lzvn_store2, lzvn_store4, lzvn_load4,
lzvn_copy64); a bridge wrapper proves the CBMC contract callers replace emit
with. Loop annotations and ghost state are ACSL; the body is unchanged."""
from pathlib import Path
import re
import argparse
import sys
sys.dont_write_bytecode=True
from wp_common import verify
import cbmc_acsl


def generate(source):
    a=source.index('LZVN_INLINE unsigned char *emit(')
    b=source.index('static inline int32_t offset_to_s32',a)
    body=source[a:b]
    body=body.replace('  size_t x;\n', '''  size_t x;
  /*@ ghost unsigned char *const q_base=q; */
  /*@ ghost const unsigned char *const p_base=p; */
  /*@ ghost const size_t original_L=L; */
''',1)
    body=body.replace('  while (L > 15)',r'''
  /*@ loop invariant 0<=L<=original_L;
      loop invariant p==p_base+(original_L-L);
      loop invariant \base_addr(q)==\base_addr(q_base);
      loop invariant 0<=q-q_base<=q1-q_base;
      loop invariant L==0 || L%271==original_L%271;
      loop assigns L,x,p,q,q_base[0 .. q1-q_base-1];
      loop variant L;
  */
  while (L > 15)''',1)
    body=body.replace('  while (M > 15)',r'''
  /*@ loop invariant \base_addr(q)==\base_addr(q_base);
      loop invariant 0<q-q_base<=q1-q_base;
      loop assigns M,x,q,q_base[0 .. q1-q_base-1];
      loop variant M;
  */
  while (M > 15)''',1)
    store2 = cbmc_acsl.wrapper_contract('lzvn_store2.c', 'proof_store2', 'store2')
    store4 = cbmc_acsl.wrapper_contract('lzvn_words.c', 'proof_store4', 'store4')
    load4 = cbmc_acsl.wrapper_contract('lzvn_words.c', 'proof_load4', 'load4',
                                       {'proof_load_word': 'proof_load4', 'load_word': 'load4',
                                        'word_type': 'uint32_t', 'WORD_BYTES': '4'})
    copy64 = cbmc_acsl.function_clauses(source, 'lzvn_copy64')
    cbmc = cbmc_acsl.function_clauses(source, 'emit')
    cbmc_acsl.check_pairs(cbmc)
    return (r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
#define LZVN_INLINE static
#define LZVN_ENCODE_MAX_DISTANCE 65535
#define LZVN_EMIT_BYTE(dst,b) (*(dst)++=(b))
#define store2 proof_store2
#define store4 proof_store4
#define load4 proof_load4
''' + cbmc_acsl.proof_max_object()
      + cbmc_acsl.declaration('void proof_store2(unsigned char *destination, uint16_t value)', store2)
      + cbmc_acsl.declaration('void proof_store4(unsigned char *destination, uint32_t value)', store4)
      + cbmc_acsl.declaration('uint32_t proof_load4(const unsigned char *source)', load4)
      + cbmc_acsl.declaration('unsigned char *lzvn_copy64(unsigned char *restrict dst, const unsigned char *restrict src, size_t nbytes)', copy64)
      + r'''/*@ requires 0<=L<=PTRDIFF_MAX-8;
    requires M>=3 || (M==2 && D==D_prev && (L%271==0 || L%271>3));
    requires 1<=D<=LZVN_ENCODE_MAX_DISTANCE;
    requires \base_addr(q)==\base_addr(q1);
    requires 0<=q1-q<=PTRDIFF_MAX;
    requires \valid(q+(0 .. q1-q-1));
    requires \valid_read(p+(0 .. L+7));
    requires \separated(q+(0 .. q1-q-1),p+(0 .. L+7));
    assigns q[0 .. q1-q-1],\result \from q,q1,L,M,D,D_prev,p[0 .. L+7];
    ensures \base_addr(\result)==\base_addr(q);
    ensures 0<=\result-q<=q1-q;
    ensures \result==q1 || q<\result;
*/
''' + body + cbmc_acsl.bridge(
        'proof_emit_cbmc_contract',
        'unsigned char *proof_emit_cbmc_contract(const unsigned char *p, unsigned char *q, unsigned char *q1, size_t L, size_t M, size_t D, size_t D_prev)',
        'return emit(p, q, q1, L, M, D, D_prev);', cbmc,
        extra=['cbmc_object_size: q1-q<=PTRDIFF_MAX']))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--mutants',action='store_true')
    args=parser.parse_args()
    root=Path(__file__).resolve().parents[3]
    source=(root/'crates/crushlzfse/csrc/lzvn_encode_base.c').read_text()
    header=(root/'crates/crushlzfse/csrc/lzvn_encode_base.h').read_text()
    assert re.search(r'#define LZVN_ENCODE_MAX_DISTANCE\s*\\\s*0xffff',header), 'shipping distance limit changed'
    output=root/'harness/build/proofs-frama-lzvn-match'
    output.mkdir(parents=True,exist_ok=True)
    verify('match',generate(source),output,['emit','proof_emit_cbmc_contract'],1819,split=True,
           harness_functions=['proof_emit_cbmc_contract'])
    if args.mutants:
        a=source.index('LZVN_INLINE unsigned char *emit(')
        b=source.index('static inline int32_t offset_to_s32',a)
        for name,old,new in [
            ('match_no_capacity','if ((size_t)(q1 - q) <= 8)','if (0)'),
            ('match_no_progress','M -= x;','M -= 0;'),
            ('match_pointer_past_end','if ((size_t)(q1 - q) <= 8)','if (q + 8 >= q1)'),
        ]:
            piece=source[a:b]
            assert old in piece
            mutant=source[:a]+piece.replace(old,new)+source[b:]
            verify(name,generate(mutant),output,['emit'],50,False,
                   split=True)


if __name__=='__main__':
    main()
