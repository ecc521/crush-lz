#!/usr/bin/env python3
"""Full-domain shipping literal emitter; copy8 and store2 are CBMC targets.

The production emitter body is extracted unchanged; loop annotations and
ghost state are ACSL. Callee contracts are translated from the CBMC
contracts their targets enforce (lzvn_copy8, lzvn_store2), and a bridge
wrapper proves the CBMC contract callers replace emit_literal with.
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl


def generate(source):
    a = source.index('LZVN_INLINE unsigned char *emit_literal(')
    b = source.index('// ===============================================================', a)
    body = source[a:b]
    body = body.replace('  size_t x;\n', '''  size_t x;
  /*@ ghost unsigned char *const q_base=q; */
  /*@ ghost const unsigned char *const p_base=p; */
  /*@ ghost const size_t original_L=L; */
''', 1)
    body = body.replace('  while (L > 15)', r'''
  /*@ loop invariant 0<=L<=original_L;
      loop invariant p==p_base+(original_L-L);
      loop invariant \base_addr(q)==\base_addr(q_base);
      loop invariant 0<=q-q_base<=q1-q_base;
      loop invariant original_L==L || q-q_base>0;
      loop invariant original_L==L ==> q==q_base;
      loop assigns L,x,p,q,q_base[0 .. q1-q_base-1];
      loop variant L;
  */
  while (L > 15)''', 1)
    store2 = cbmc_acsl.wrapper_contract('lzvn_store2.c', 'proof_store2', 'store2')
    copy8 = cbmc_acsl.function_clauses(source, 'lzvn_copy8')
    cbmc = cbmc_acsl.function_clauses(source, 'emit_literal')
    cbmc_acsl.check_pairs(cbmc)
    return (r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
#define LZVN_INLINE static
#define LZVN_EMIT_BYTE(dst,b) (*(dst)++=(b))
#define store2 proof_store2
''' + cbmc_acsl.declaration('void proof_store2(unsigned char *destination, uint16_t value)', store2)
      + cbmc_acsl.declaration('unsigned char *lzvn_copy8(unsigned char *restrict dst, const unsigned char *restrict src, size_t nbytes)', copy8)
      + r'''/*@ requires 0<=L<=PTRDIFF_MAX;
    requires \base_addr(q)==\base_addr(q1);
    requires 0<=q1-q<=PTRDIFF_MAX;
    requires \valid(q+(0 .. q1-q-1));
    requires \valid_read(p+(0 .. L-1));
    requires \separated(q+(0 .. q1-q-1),p+(0 .. L-1));
    assigns q[0 .. q1-q-1],\result \from q,q1,L,p[0 .. L-1];
    ensures \base_addr(\result)==\base_addr(q);
    ensures 0<=\result-q<=q1-q;
    ensures \result==q1 || (L==0 ? \result==q : q<\result);
*/
''' + body + cbmc_acsl.bridge(
        'proof_emit_literal_cbmc_contract',
        'unsigned char *proof_emit_literal_cbmc_contract(const unsigned char *p, unsigned char *q, unsigned char *q1, size_t L)',
        'return emit_literal(p, q, q1, L);', cbmc,
        extra=['cbmc_object_size: q1-q<=PTRDIFF_MAX && L<=PTRDIFF_MAX']))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--mutants',action='store_true')
    args=parser.parse_args()
    root=Path(__file__).resolve().parents[3]
    source=(root/'crates/crushlzfse/csrc/lzvn_encode_base.c').read_text()
    output=root/'harness/build/proofs-frama-lzvn-literal'
    output.mkdir(parents=True,exist_ok=True)
    verify('literal',generate(source),output,['emit_literal','proof_emit_literal_cbmc_contract'],122,split=True,
           harness_functions=['proof_emit_literal_cbmc_contract'])
    if args.mutants:
        for name,old,new in [
            ('literal_no_capacity','if ((size_t)(q1 - q) <= L + 10)','if (0)'),
            ('literal_no_progress','L -= x;','L -= 0;'),
            ('literal_pointer_past_end','if ((size_t)(q1 - q) <= L + 10)','if (q + L + 10 >= q1)'),
        ]:
            a=source.index('LZVN_INLINE unsigned char *emit_literal(')
            b=source.index('// ===============================================================',a)
            piece=source[a:b]
            assert piece.count(old)==1
            mutant=source[:a]+piece.replace(old,new)+source[b:]
            verify(name,generate(mutant),output,['emit_literal'],20,False,
                   split=True)


if __name__=='__main__':
    main()
