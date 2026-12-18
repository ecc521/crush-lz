#!/usr/bin/env python3
"""Actual literal writer's recomputing path without caller-provided ghost data.

The verified prefix builder constructs local analysis-only prefix storage.
Its writes do not affect the shipping state, input or output. Original writer
operations are retained, with known_total<0 as the path requirement. Existing
pack/table arithmetic and reviewed native SIMD dependencies remain explicit.
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode=True
import literal_writer
from wp_common import verify
from rewrite_check import Rewrite
RECOMPUTE_REWRITE=Rewrite('literal_writer\'s edits, plus a local prefix array filled by proof_literal_prefix (assigns only it) '
                          'before the total is computed',
                          subs=literal_writer.LITERAL_SUBS+[('total = known_total >= 0 ? known_total : zbm_literal_total(bmaps, cnt);',
                              'unsigned prefix[ZBM_MAX_BITMAP_COUNT+1]; proof_literal_prefix(bmaps,cnt,prefix); '
                              'total = known_total >= 0 ? known_total : zbm_literal_total(bmaps, cnt);')])


def generate(source):
    g=literal_writer.generate(source)
    pos=g.index('static int zbm_emit_literals(');a=g.rfind('/*@',0,pos)
    contract=g[a:pos]
    lines=contract.splitlines(keepends=True)
    lines=[line for line in lines if not ('requires' in line and 'prefix' in line)]
    contract=''.join(lines).replace(',prefix[0 .. state->bmp_cnt]','')
    contract=contract.replace(' assigns state->dest', ' requires known_total<0;\n assigns state->dest',1)
    contract=contract.replace('*/',r' ensures state->written==\old(state->written)+(state->dest-\old(state->dest));'+'\n'+r' ensures 0<=state->dest-\old(state->dest)<=8*state->bmp_cnt;'+'\n*/',1)
    g=g[:a]+contract+g[pos:]
    # A supplied total must be the true sum, so both branches of the total
    # are live (no dead code), and the recomputed path is the known one.
    pos=g.index('static void proof_literal_prefix(');a=g.rfind('/*@',0,pos)
    head,tail=g[:a],g[a:]
    pos=tail.index('static void proof_literal_prefix(')
    contract,body=tail[:pos],tail[pos:]
    old='     ensures prefix[0]==0;';assert contract.count(old)==1
    contract=contract.replace(old,old+'\n     ensures \\forall integer q; 0 <= q <= cnt ==> prefix[q]==lsum(bmaps,q);')
    old='     loop invariant prefix[0]==0;';assert body.count(old)==1
    body=body.replace(old,old+'\n     loop invariant \\forall integer q; 0 <= q <= i ==> prefix[q]==lsum(bmaps,q);',1)
    logic=('/*@ logic integer lsum{L}(struct zbm_bmap *b,integer n) = n<=0 ? 0 : lsum(b,n-1)+pc(b[n-1].bitmap); */\n')
    g=head+logic+contract+body
    old=' requires known_total<0;\n';assert g.count(old)==1
    g=g.replace(old,' requires known_total<0 || known_total==lsum(&state->bitmaps[0],state->bmp_cnt);\n')
    old='long known_total,const unsigned *prefix)';assert g.count(old)==1
    g=g.replace(old,'long known_total)')
    old='    total = known_total >= 0 ? known_total : zbm_literal_total(bmaps, cnt);';assert g.count(old)==1
    g=g.replace(old,'    unsigned prefix[ZBM_MAX_BITMAP_COUNT+1];\n    proof_literal_prefix(bmaps,cnt,prefix);\n'+old)
    return g


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-literal-recompute');output.mkdir(parents=True,exist_ok=True)
    functions=['proof_literal_prefix','zbm_emit_literals','proof_trial_destination']
    verify('literal_recompute',generate(source),output,functions,760,split=True,
           harness_functions=('proof_literal_prefix','proof_trial_destination'),
           transformed={'zbm_emit_literals':RECOMPUTE_REWRITE})
    if args.mutants:
        a=source.index('static int zbm_emit_literals(')
        b=source.index('#if defined(ZBM_PROOF) && defined(ZBM_PROOF_SELECTOR_VALUES)',a)
        body=source[a:b]
        variants=[('missing_tail_limit','j < 8 && s != state->src_end','j < 8'),
                  ('extra_written_byte','state->written += (uint32_t)(d - state->dest);',
                   'state->written += (uint32_t)(d - state->dest) + 1;')]
        for tag,old,new in variants:
            assert body.count(old)==1,'mutation site changed'
            changed=source[:a]+body.replace(old,new)+source[b:]
            verify(tag,generate(changed),output,functions,684 if tag=='missing_tail_limit' else 760,False,split=True)


if __name__=='__main__':
    main()
