#!/usr/bin/env python3
"""Shipping row-tier chunk: zbm_decide_chunk_row and
zbm_build_compressed_chunk_row.

The decision composes zbm_row_prepare_index and zbm_row_index_range (their
CBMC contracts restated), the block loop dispatcher (frama/row_loop.py) and
the generic block (frama/row_generic.py). It ends with every block of the
chunk decided, the counts and pair keys in range, the candidate lists in
[8, block position] when recording, and the literal total equal to a ghost
prefix of the bitmaps' popcounts (frama/literal_totals.py). The builder
hands both to the literal writer (frama/literal_writer.py), then calls the
metadata caller (frama/build_metadata.py).
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode=True
from wp_common import POINTER_FRAMES, DOMAIN, verify
from row_common import SCRATCH, row_defines, PREFIX_END, BUF, TAB, TAB2, CAND, POS, PREDICATES, TABLES_OK, GEOMETRY, KEPT, ROW_PARAMS
import row_generic, row_loop, build_metadata, literal_writer

HDR='sizeof(struct zbm_chunk_hdr)'
OUT='state->dest-HDR+(0 .. state->dest_end-state->dest+HDR-1)'.replace('HDR',HDR)
# Headroom for the literals (8 a block) and the metadata (4 a block and
# the table) past whatever the destination still holds.
BOUND='UINT32_MAX-12*ZBM_MAX_BITMAP_COUNT-ZBM_BITMAP_BYTECNT-64'
TAB2_RANGE='state->row_tab2[0 .. (state->row_tab2==\\null ? -1 : 65535)]'
NCAND_RANGE='state->dp_ncand[0 .. (state->dp_recording ? ZBM_MAX_BITMAP_COUNT-1 : -1)]'
CAND_RANGE='state->dp_cand[0 .. (state->dp_recording ? ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1 : -1)]'

PREFIX_OK=r'''(prefix[0]==0 &&
   (\forall integer q; 0 <= q < state->bmp_cnt ==> prefix[q+1]==prefix[q]+pc(state->bitmaps[q].bitmap)) &&
   (\forall integer q; 0 <= q <= state->bmp_cnt ==> 0 <= prefix[q] <= 8*q && prefix[q]<=prefix[state->bmp_cnt]))'''

# frama/literal_totals.py: the ghost prefix and the shipping sum against it.
LIT=r'''
/*@ requires \valid_read(bmaps+(0 .. cnt-1));
 requires 0 <= cnt <= ZBM_MAX_BITMAP_COUNT;
 requires \valid(prefix+(0 .. cnt));
 requires \separated(bmaps+(0 .. cnt-1),prefix+(0 .. cnt));
 assigns prefix[0 .. cnt];
 ensures prefix[0]==0;
 ensures \forall integer q; 0 <= q < cnt ==> prefix[q+1]==prefix[q]+pc(bmaps[q].bitmap);
 ensures \forall integer q; 0 <= q <= cnt ==> 0 <= prefix[q] <= 8*q;
 ensures \forall integer q; 0 <= q <= cnt ==> prefix[q]<=prefix[cnt];
*/
static void proof_literal_prefix(const struct zbm_bmap *bmaps,int cnt,unsigned *prefix);
/*@ requires 0 <= cnt <= ZBM_MAX_BITMAP_COUNT;
 requires \valid_read(bmaps+(0 .. cnt-1));
 requires \valid_read(prefix+(0 .. cnt));
 requires prefix[0]==0;
 requires \forall integer q; 0 <= q < cnt ==> prefix[q+1]==prefix[q]+pc(bmaps[q].bitmap);
 requires \forall integer q; 0 <= q <= cnt ==> 0 <= prefix[q] <= 8*q;
 assigns \nothing;
 ensures \result==prefix[cnt];
 ensures 0 <= \result <= 8*cnt;
*/
static long zbm_literal_total(const struct zbm_bmap *bmaps, int cnt,const unsigned *prefix);
'''

# zbm_row_prepare_index's CBMC contract in ACSL.
PREPARE=r'''
/*@ requires \valid(state);
 requires CRUSHLZBITMAP_MIN_ROW_HASH_BITS<=state->params.p.row.hash_bits<=CRUSHLZBITMAP_MAX_ROW_HASH_BITS;
 requires state->params.p.row.depth==1 || state->params.p.row.depth==2 || state->params.p.row.depth==4 ||
          state->params.p.row.depth==8 || state->params.p.row.depth==16;
 requires state->params.p.row.depth*(1<<state->params.p.row.hash_bits)<=ZBM_ROW_WAYS*(1<<CRUSHLZBITMAP_MAX_ROW_HASH_BITS);
 requires state->row_tab2==\null || (\valid(TAB2) && \separated(TAB2,state));
 requires state->buf_len<=0x1000000000000 && \valid_read(BUF);
 assigns state->row_sh,state->row_ways,state->row_sh2,state->row_epoch,state->index_pos,state->index_live,
  state->row_tab[0 .. 262143],TAB2_RANGE;
 ensures row_geom(state->row_ways,state->row_sh) && state->row_ways==state->params.p.row.depth;
 ensures state->row_tab2!=\null ==> 18<=state->row_sh2<=31;
 ensures state->index_live!=0 && state->index_pos==chunk_start;
*/
static void zbm_row_prepare_index(struct zbm_compress_state *state, uint32_t chunk_start);
/*@ requires \valid(state);
 requires row_geom(state->row_ways,state->row_sh);
 requires state->row_tab2==\null || (18<=state->row_sh2<=31 && \valid(TAB2) && \separated(TAB2,state));
 requires state->buf_len<=0x1000000000000 && \valid_read(BUF);
 assigns state->row_tab[0 .. 262143],TAB2_RANGE;
*/
static void zbm_row_index_range(struct zbm_compress_state *state, uint32_t from, uint32_t to);
/*@ requires \valid_read(b) && b->period_bytecnt<=2; assigns \nothing; ensures \result==4*b->bitmap+b->period_bytecnt; */
static int zbm_bmprot(const struct zbm_bmap *b);
/*@ requires \valid(d+(0 .. ZBM_POSSIBLE_BMPROTS-1)); assigns d[0 .. ZBM_POSSIBLE_BMPROTS-1];
 ensures \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> d[q]==0; */
static void proof_zero_usecnts(zbm_usecnt_t *d);
/*@ requires \valid(d+(0 .. ZBM_POSSIBLE_BMPROTS-1)); assigns d[0 .. ZBM_POSSIBLE_BMPROTS-1]; */
static void proof_zero_top(uint8_t *d);
'''.replace('TAB2_RANGE',TAB2_RANGE).replace('TAB2',TAB2).replace('BUF',BUF)

ROW_REQ=r'''
 requires \valid(state);
 requires \base_addr(chunk_src)==\base_addr(state->buf_base) && chunk_src-state->buf_base==state->preread;
 requires state->decmp_len<=CRUSHLZBITMAP_CHUNK_SIZE;
 requires state->preread+state->decmp_len<=state->buf_len<=CRUSHLZBITMAP_MAX_SRC_SIZE;
 requires state->preread==0 || state->preread>=8;
 requires \valid_read(BUF) && \separated(state,BUF);
 requires CRUSHLZBITMAP_MIN_ROW_HASH_BITS<=state->params.p.row.hash_bits<=CRUSHLZBITMAP_MAX_ROW_HASH_BITS;
 requires state->params.p.row.depth==1 || state->params.p.row.depth==2 || state->params.p.row.depth==4 ||
          state->params.p.row.depth==8 || state->params.p.row.depth==16;
 requires state->params.p.row.depth*(1<<state->params.p.row.hash_bits)<=ZBM_ROW_WAYS*(1<<CRUSHLZBITMAP_MAX_ROW_HASH_BITS);
 requires state->row_tab2==\null || (\valid(TAB2) && \separated(TAB2,state,BUF));
 ROW_PARAMS
 requires state->dp_recording ==> state->row_tab2!=\null && 1<=state->dp_cand_stride<=255 && \valid(CAND) &&
   \separated(CAND,state,BUF,TAB2) && cands_ok(state);
'''.replace('ROW_PARAMS',ROW_PARAMS.strip()).replace('TAB2',TAB2).replace('CAND',CAND).replace('BUF',BUF)

DECIDE=r'''
/*@ ROW_REQ
 requires \valid(prefix+(0 .. ZBM_MAX_BITMAP_COUNT)) && \separated(prefix+(0 .. ZBM_MAX_BITMAP_COUNT),state,BUF);
 assigns state->src,state->read,state->period,state->bmp_cnt,state->row_mru,state->row_mru2,state->row_next_diff,
  state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],
  state->row_sh,state->row_ways,state->row_sh2,state->row_epoch,state->index_pos,state->index_live,
  state->row_tab[0 .. 262143],TAB2_RANGE,NCAND_RANGE,CAND_RANGE,prefix[0 .. ZBM_MAX_BITMAP_COUNT];
 ensures \result==-1 || 0<=\result;
 ensures \result==-1 ==> \old(state->preread)==0 && state->decmp_len<8;
 ensures \result>=0 ==> state->read==state->decmp_len && state->src==chunk_src+state->decmp_len;
 ensures \result>=0 ==> 8*state->bmp_cnt-7<=state->decmp_len<=8*state->bmp_cnt && 0<=state->bmp_cnt<=ZBM_MAX_BITMAP_COUNT;
 ensures \result>=0 ==> PREFIX_OK && \result==prefix[state->bmp_cnt];
 ensures \result>=0 ==> (\forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2);
 ensures \result>=0 ==> live_counts(&state->usecnts[0]);
 ensures \result>=0 ==> (\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt);
 ensures state->dp_recording ==> cands_ok(state);
 ensures \result>=0 && state->dp_recording ==> recorded(state,(\old(state->preread)==0 ? 1 : 0),state->bmp_cnt);
*/
'''.replace('ROW_REQ',ROW_REQ.strip()).replace('TAB2_RANGE',TAB2_RANGE).replace('NCAND_RANGE',NCAND_RANGE).replace('CAND_RANGE',CAND_RANGE) \
   .replace('PREFIX_OK',PREFIX_OK).replace('BUF',BUF)

BUILDER=r'''
/*@ requires \valid(state);
 requires state->read==0 && HDR<=state->written;
 requires state->dp_recording==0;
 requires \base_addr(state->dest)==\base_addr(state->dest_end);
 requires 0<=state->dest_end-state->dest<=0x1000000000000;
 requires \valid(OUT) && \separated(state,OUT) && \separated(OUT,BUF);
 requires \separated(&zbm_pack_row[0]+(0 .. 255),&proof_hdr_cell,OUT,state);
 requires \separated(&proof_hdr_cell,state,BUF);
 requires state->src_end==state->src+state->decmp_len;
 requires state->written+(state->dest_end-state->dest)<=BOUND;
 ROW_REQ
 assigns @SCRATCH,state->dest[-HDR .. state->dest_end-state->dest-1],proof_hdr_cell,TAB2_RANGE,CAND_RANGE;
 ensures \result==0 || \result==ZBM_CANT_COMPRESS;
 ensures state->decmp_len==\old(state->decmp_len) && state->dest_end==\old(state->dest_end);
 ensures state->preread==\old(state->preread) && state->buf_base==\old(state->buf_base) && state->buf_len==\old(state->buf_len);
 ensures \base_addr(state->dest)==\base_addr(\old(state->dest));
 ensures state->dest-\old(state->dest)==state->written-\old(state->written);
 ensures 0<=state->dest-\old(state->dest) && 0<=state->dest_end-state->dest;
 ensures state->read<=state->decmp_len && state->src==\old(state->src)+state->read;
 ensures \result==0 ==> state->read==state->decmp_len && \old(state->written)<=state->written;
 ensures state->dp_recording==0;
*/
'''.replace('@SCRATCH',SCRATCH).replace('ROW_REQ',ROW_REQ.replace('chunk_src','state->src').strip()).replace('OUT',OUT).replace('HDR',HDR) \
   .replace('BUF',BUF).replace('BOUND',BOUND).replace('TAB2_RANGE',TAB2_RANGE).replace('NCAND_RANGE',NCAND_RANGE).replace('CAND_RANGE',CAND_RANGE)

HDR_MODEL=r'''
struct zbm_cmp_chunk_hdr proof_hdr_cell;
/*@ requires \valid(p+(0 .. sizeof(struct zbm_cmp_chunk_hdr)-1));
 assigns \result \from p;
 ensures \result==&proof_hdr_cell;
*/
struct zbm_cmp_chunk_hdr *proof_hdr_at(uint8_t *p);
'''


def sub(text,old,new,count=1):
    assert text.count(old)==count,old
    return text.replace(old,new)


def cut(source,start,end):
    a=source.index(start);b=source.index(end,a)
    return source[a:b]


def contract_of(text,signature):
    """The contract before @signature in @text, and the declaration."""
    pos=text.index(signature);a=text.rfind('/*@',0,pos);end=text.index('{',pos)
    return text[a:pos]+text[pos:end].rstrip()+';\n'


def decide_text(source):
    body=cut(source,'static long zbm_decide_chunk_row(','static int zbm_build_compressed_chunk_row(')
    body=sub(body,'static long zbm_decide_chunk_row(struct zbm_compress_state *state, const uint8_t *chunk_src)',
             'static long zbm_decide_chunk_row(struct zbm_compress_state *state, const uint8_t *chunk_src, unsigned *prefix)')
    body=sub(body,'    return zbm_literal_total(state->bitmaps, state->bmp_cnt);',
             '    proof_literal_prefix(state->bitmaps, state->bmp_cnt, prefix);\n'
             '    return zbm_literal_total(state->bitmaps, state->bmp_cnt, prefix);')
    body=sub(body,'    memset(state->usecnts, 0, sizeof(state->usecnts));','    proof_zero_usecnts(state->usecnts);')
    body=sub(body,'    while(state->read < state->decmp_len)\n',r'''    /*@ loop invariant state->read<=state->decmp_len && (state->read%8==0 || state->read==state->decmp_len);
     loop invariant 8*state->bmp_cnt-7<=state->read<=8*state->bmp_cnt;
     loop invariant state->src==state->buf_base+@POS && @POS>=8;
     loop invariant row_geom(state->row_ways,state->row_sh) && (state->row_tab2!=\null ==> 18<=state->row_sh2<=31);
     loop invariant *&run_bmprot==-1 || (0<=run_bmprot<ZBM_POSSIBLE_BMPROTS && run_bmprot%4!=3);
     loop invariant 0<=run_len<=state->bmp_cnt;
     loop invariant KEPT;
     loop invariant state->dp_recording ==> recorded(state,(state->preread==0 ? 1 : 0),state->bmp_cnt);
     loop assigns state->src,state->read,state->period,state->bmp_cnt,state->row_mru,state->row_mru2,
      state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],
      state->row_tab[0 .. 262143],TAB2_RANGE,state->index_pos,NCAND_RANGE,CAND_RANGE,run_bmprot,run_len;
     loop variant state->decmp_len-state->read;
     */
    while(state->read < state->decmp_len)
'''.replace('@POS',POS).replace('KEPT',KEPT.strip()).replace('TAB2_RANGE',TAB2_RANGE).replace('NCAND_RANGE',NCAND_RANGE).replace('CAND_RANGE',CAND_RANGE).replace('*&run_bmprot','run_bmprot'))
    return body


def builder_text(source):
    body=cut(source,'static int zbm_build_compressed_chunk_row(','/* ------------------------------------------------------------------ */')
    body=sub(body,'    hdr = (struct zbm_cmp_chunk_hdr *)state->dest;','    hdr = proof_hdr_at(state->dest);')
    body=sub(body,'    memset(state->is_top_estimate, 0, sizeof(state->is_top_estimate));','    proof_zero_top(state->is_top_estimate);')
    # Ghost: the popcount prefix the decision fills and the writer reads.
    body=sub(body,'    long data_bytes;\n','    long data_bytes;\n    unsigned proof_prefix[ZBM_MAX_BITMAP_COUNT + 1];\n')
    body=sub(body,'    data_bytes = zbm_decide_chunk_row(state, chunk_src);','    data_bytes = zbm_decide_chunk_row(state, chunk_src, proof_prefix);')
    body=sub(body,'    err = zbm_emit_literals(state, chunk_src, data_bytes);','    err = zbm_emit_literals(state, chunk_src, data_bytes, proof_prefix);')
    return body


def generate(source,mutant=None,builder=True):
    if mutant:
        old,new=mutant
        a=source.index('static long zbm_decide_chunk_row(')
        i=source.index(old,a)
        source=source[:i]+new+source[i+len(old):]
    g=source[:source.index(PREFIX_END)]+PREDICATES+row_defines(source)
    # pc, consumed and the writer's pack models, as frama/literal_writer.py states them.
    lw=literal_writer.generate(source)
    g+=lw[lw.index('/*@ logic integer consumed('):lw.index('*/',lw.index('/*@ logic integer consumed('))+3]+'\n'
    g+=r'''/*@ assigns \nothing; ensures 0 <= \result <= 8; ensures \result==pc(v); */ static uint8_t zbm_popcount8(uint8_t v);
'''
    g+=LIT+PREPARE+HDR_MODEL
    g+=row_loop.CONTRACT.replace('run_bmprot_io','run_bmprot').replace('run_len_io','run_len')
    g+='static void zbm_row_loop(struct zbm_compress_state *state, int *run_bmprot, int *run_len);\n'
    gen=row_generic.GENERIC
    g+=gen+'static void zbm_decide_block_row_generic(struct zbm_compress_state *state, int *run_bmprot, int *run_len);\n'
    g+=DECIDE+decide_text(source)
    if builder:
        lw_body=literal_writer.generate(source)
        g+='static const uint8_t zbm_pack_row[256][16];\n'
        g+=contract_of(lw_body,'static int zbm_emit_literals(')
        bm=build_metadata.generate(source)
        g+=contract_of(bm,'static int zbm_build_metadata(')
        g+=BUILDER+builder_text(source)
    return g


FUNCTIONS=['zbm_decide_chunk_row','zbm_build_compressed_chunk_row']
MUTANTS=[
    ('row_chunk_no_short_first','        if(state->decmp_len < 8)\n            return -1;\n',''),
    ('row_chunk_no_generic_loop','    while(state->read < state->decmp_len)\n        zbm_decide_block_row_generic(state, &run_bmprot, &run_len);\n',''),
]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-row-chunk');output.mkdir(parents=True,exist_ok=True)
    g=generate(source)
    if args.emit:
        (output/'row_chunk.c').write_text(g)
        return
    verify('row_chunk',g,output,FUNCTIONS,1,split=True,allowed_warnings=POINTER_FRAMES)
    if args.mutants:
        for tag,old,new in MUTANTS:
            verify(tag,generate(source,(old,new),builder=False),output,['zbm_decide_chunk_row'],50,False,split=True,
                   allowed_warnings=POINTER_FRAMES)


if __name__=='__main__':
    main()
