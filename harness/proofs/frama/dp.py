#!/usr/bin/env python3
"""Shipping DP tier: zbm_dp_literals, the per-block recurrence,
zbm_decide_chunk_dp and zbm_build_compressed_chunk_dp.

The recurrence's row body is proved as a function of its own (proof_dp_row,
the source text verbatim between the row's declarations and its argmin
store). Its stay lookups index the previous row's costs by the largest
matching lane, so only the lanes' bounds matter: an and is at most either
operand, an or at most their sum, and the reduction returns one of its
lanes. The recording pass is the row decision (frama/row_chunk.py), whose
candidate lists hold periods in [8, block position]; the backtrack follows
a parent only inside the previous row's list. Pass 3 commits through
zbm_append_new_bitmap (frama/append_bitmap.py).

The builder scores each iteration (frama/score_trial.py) and keeps the best
through the snapshot copies (frama/snapshot_values.py), then hands the
literal writer (frama/literal_writer.py) a ghost popcount prefix of the
restored bitmaps (frama/literal_totals.py) and calls the metadata caller.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode=True
from wp_common import POINTER_FRAMES, verify
from row_common import SCRATCH, row_defines, PREFIX_END, BUF, TAB2, POS, PREDICATES, KEPT
import row_chunk, row_generic, literal_writer, append_bitmap, score_trial, snapshot_values, build_metadata

CANDP='state->dp_cand+(0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride+ZBM_DP_CAND_PAD-1)'
PARENT='state->dp_parent+(0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1)'
CAND_RANGE='state->dp_cand[0 .. (state->dp_cand==\\null ? -1 : ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1)]'
PARENT_RANGE='state->dp_parent[0 .. (state->dp_cand==\\null ? -1 : ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1)]'
TAB2_RANGE=row_chunk.TAB2_RANGE
FIRST='(state->preread==0 ? 1 : 0)'

INTRINSICS=r'''
/*@ requires \valid_read(p+(0 .. 7)); assigns \nothing; */ uint16x8_t P_vld1q_u16(const uint16_t *p);
/*@ assigns \nothing; ensures \forall integer l; 0<=l<8 ==> \result.v[l]==x; */ uint16x8_t P_vdupq_n_u16(uint16_t x);
/*@ assigns \nothing; */ uint16x8_t P_vceqq_u16(uint16x8_t a, uint16x8_t b);
/*@ assigns \nothing; */ uint16x8_t P_vcltq_u16(uint16x8_t a, uint16x8_t b);
/*@ assigns \nothing; ensures \forall integer l; 0<=l<8 ==> \result.v[l]<=a.v[l] && \result.v[l]<=b.v[l]; */
uint16x8_t P_vandq_u16(uint16x8_t a, uint16x8_t b);
/*@ assigns \nothing; ensures \forall integer l; 0<=l<8 ==> \result.v[l]<=a.v[l]+b.v[l]; */
uint16x8_t P_vorrq_u16(uint16x8_t a, uint16x8_t b);
/*@ assigns \nothing;
 ensures \result==v.v[0] || \result==v.v[1] || \result==v.v[2] || \result==v.v[3] ||
         \result==v.v[4] || \result==v.v[5] || \result==v.v[6] || \result==v.v[7];
*/
uint16_t P_vmaxvq_u16(uint16x8_t v);
'''

HELPERS=r'''
/*@ requires \valid_read(p+(0 .. 7)); assigns \nothing; */
static uint64_t zbm_load_u64(const uint8_t *p);
/*@ assigns \nothing; */
static uint8_t zbm_diff_bitmap(uint64_t x);
/*@ requires size<=8 && \valid_read(bytes1+(0 .. size-1)) && \valid_read(bytes2+(0 .. size-1));
 assigns \nothing;
*/
static uint8_t zbm_calculate_bitmap(const uint8_t *bytes1, const uint8_t *bytes2, uint8_t size, uint16_t period);
/* The pair key, as the zbm_encoder_bmprot CBMC target checks it. */
/*@ requires 0<=pbc<=2; assigns \nothing; ensures \result==4*bitmap+pbc; */
int proof_bmprot_of(uint8_t bitmap, int pbc);
#define zbm_bmprot_of(b, pbc) proof_bmprot_of(b, pbc)
'''

GEOM=r'''
 requires \base_addr(chunk_src)==\base_addr(state->buf_base) && chunk_src-state->buf_base==state->preread;
 requires state->decmp_len<=CRUSHLZBITMAP_CHUNK_SIZE && state->preread+state->decmp_len<=state->buf_len;
 requires \valid_read(BUF) && \separated(state,BUF);
'''.replace('BUF',BUF)

DP_LIT=r'''
/*@ requires \valid_read(state);
 GEOM
 requires 0<=blk && 8*blk<state->decmp_len;
 requires \valid(out_bytecnt) && \valid(out_bitmap) && \separated(out_bytecnt,out_bitmap,state,BUF);
 assigns *out_bytecnt,*out_bitmap;
 ensures *out_bytecnt==(state->decmp_len-8*blk<8 ? state->decmp_len-8*blk : 8);
 ensures -1<=\result<=8;
*/
'''.replace('GEOM',GEOM.strip()).replace('BUF',BUF)

ROW_FN=r'''
struct proof_dp_next { long gmin; int gidx; };
/*@ requires \valid(state);
 GEOM
 requires 1<=i<ZBM_MAX_BITMAP_COUNT && 8*i<state->decmp_len;
 requires stride==state->dp_cand_stride && 1<=stride<=255;
 requires \valid_read(CANDP) && \valid(PARENT) && \separated(PARENT,CANDP,state,BUF) && \separated(CANDP,state);
 requires cands_ok(state) && state->dp_ncand[i]>=1 && state->dp_ncand[i-1]>=1;
 requires gmin<=ZBM_DP_INF;
 requires \valid(prev+(0 .. ZBM_GREEDY_MAX_CANDS-1)) && \valid(cur+(0 .. ZBM_GREEDY_MAX_CANDS-1));
 requires \separated(prev+(0 .. ZBM_GREEDY_MAX_CANDS-1),cur+(0 .. ZBM_GREEDY_MAX_CANDS-1),state,BUF,CANDP,PARENT);
 assigns cur[0 .. ZBM_GREEDY_MAX_CANDS-1],state->dp_parent[i*stride .. i*stride+stride-1];
 ensures \result.gmin<=ZBM_DP_INF;
 ensures 0<=\result.gidx<state->dp_ncand[i];
*/
'''.replace('GEOM',GEOM.strip()).replace('CANDP',CANDP).replace('PARENT',PARENT).replace('BUF',BUF)

LISTS=r'''(state->dp_lists_ready ==> state->dp_cand!=\null && cands_ok(state) &&
   0<=state->dp_nblocks<=ZBM_MAX_BITMAP_COUNT && 8*state->dp_nblocks-7<=state->decmp_len<=8*state->dp_nblocks &&
   recorded(state,FIRST,state->dp_nblocks))'''.replace('FIRST',FIRST)

SHAPE=r'''0<=state->bmp_cnt<=ZBM_MAX_BITMAP_COUNT &&
   (\forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2) &&
   (\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt) &&
   live_counts(&state->usecnts[0])'''

DP_REQ=r'''
 ROW_REQ
 requires state->dp_recording==0;
 requires state->dp_cand!=\null ==> state->row_tab2!=\null && 1<=state->dp_cand_stride<=255 &&
   \valid(CANDP) && \valid(PARENT) && \separated(CANDP,PARENT,state,BUF,TAB2);
 requires LISTS;
'''.replace('ROW_REQ',row_chunk.ROW_REQ.strip()).replace('CANDP',CANDP).replace('PARENT',PARENT) \
   .replace('LISTS',LISTS).replace('TAB2',TAB2).replace('BUF',BUF)

DECIDE=r'''
/*@ DP_REQ
 assigns state->src,state->read,state->period,state->bmp_cnt,state->row_mru,state->row_mru2,state->row_next_diff,
  state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],
  state->row_sh,state->row_ways,state->row_sh2,state->row_epoch,state->index_pos,state->index_live,
  state->row_tab[0 .. 262143],TAB2_RANGE,state->dp_ncand[0 .. ZBM_MAX_BITMAP_COUNT-1],
  state->dp_recording,state->dp_lists_ready,state->dp_nblocks,state->dp_argmin_row[0 .. ZBM_MAX_BITMAP_COUNT-1],
  state->dp_chosen[0 .. ZBM_MAX_BITMAP_COUNT-1],CAND_RANGE,PARENT_RANGE;
 ensures \result==-1 || 0<=\result;
 ensures state->dp_recording==0;
 ensures LISTS;
 ensures \result>=0 ==> state->read==state->decmp_len && state->src==chunk_src+state->decmp_len;
 ensures \result>=0 ==> 8*state->bmp_cnt-7<=state->decmp_len<=8*state->bmp_cnt;
 ensures \result>=0 ==> SHAPE && \result<=8*state->bmp_cnt;
*/
'''.replace('DP_REQ',DP_REQ.strip()).replace('TAB2_RANGE',TAB2_RANGE).replace('CAND_RANGE',CAND_RANGE) \
   .replace('PARENT_RANGE',PARENT_RANGE).replace('LISTS',LISTS).replace('SHAPE',SHAPE)

ZERO=r'''
/*@ requires \valid(d+(0 .. ZBM_MAX_BITMAP_COUNT-1)); assigns d[0 .. ZBM_MAX_BITMAP_COUNT-1];
 ensures \forall integer q; 0<=q<ZBM_MAX_BITMAP_COUNT ==> d[q]==0; */
static void proof_zero_ncand(uint8_t *d);
'''


def sub(text,old,new,count=1):
    assert text.count(old)==count,(old,text.count(old))
    return text.replace(old,new)


def rename(text):
    return re.sub(r'\b(v[a-z0-9_]+)\(',r'P_\1(',text)


def dp_defines(source):
    names=('ZBM_DP_CAND_PAD','ZBM_DP_INF','ZBM_DP_FROM_MIN')
    lines=[l for l in source.splitlines() if any(l.startswith('#define '+n+' ') for n in names)]
    assert len(lines)==len(names),lines
    return '\n'.join(lines)+'\n'


def contract_of(text,signature):
    pos=text.index(signature);a=text.rfind('/*@',0,pos);end=text.index('{',pos)
    return text[a:pos]+text[pos:end].rstrip()+';\n'


def decide_source(source):
    return source[source.index('static long zbm_decide_chunk_dp('):source.index('struct zbm_beam_node {')]


ROW_START='        int np = state->dp_ncand[i], npp = state->dp_ncand[i - 1];\n'
ROW_END='        state->dp_argmin_row[i] = (uint8_t)gidx;\n'


def row_fn(source):
    body=decide_source(source)
    a=body.index(ROW_START);b=body.index(ROW_END,a)
    row=body[a:b]
    row=sub(row,'            for(k = 0; k + 1 < np; k += 2) {',r'''            /*@ loop invariant 0<=k<=np && next_gmin<=ZBM_DP_INF && 0<=next_gidx<np;
             loop assigns k,j,next_gmin,next_gidx,cur[0 .. ZBM_GREEDY_MAX_CANDS-1],parents[0 .. np-1];
             loop variant np-k;
             */
            for(k = 0; k + 1 < np; k += 2) {''')
    row=sub(row,'        } else {\n            for(k = 0; k < np; ++k) {',r'''        } else {
            /*@ loop invariant 0<=k<=np && next_gmin<=ZBM_DP_INF && 0<=next_gidx<np;
             loop assigns k,j,bytecnt,next_gmin,next_gidx,cur[0 .. ZBM_GREEDY_MAX_CANDS-1],parents[0 .. np-1];
             loop variant np-k;
             */
            for(k = 0; k < np; ++k) {''')
    # The scalar stay lookups (a stride above 32).
    for v in ('0','1',''):
        row=sub(row,f'''                    for(j = 0; j < npp; ++j) {{
                        if(prev_cands[j] == p{v}) {{''',f'''                    /*@ loop invariant 0<=j<=npp && stay_best{v}<=ZBM_DP_INF && (parent{v}==ZBM_DP_FROM_MIN || 0<=parent{v}<npp);
                     loop assigns j,stay_best{v},parent{v};
                     loop variant npp-j;
                     */
                    for(j = 0; j < npp; ++j) {{
                        if(prev_cands[j] == p{v}) {{''',count=2 if v=='' else 1)
    row=rename(row)
    return (ROW_FN+'static struct proof_dp_next proof_dp_row(struct zbm_compress_state *state, const uint8_t *chunk_src,\n'
            '    int i, int stride, long gmin, long *prev, long *cur)\n{\n    int k, j, bytecnt;\n'+row+
            '    {\n        struct proof_dp_next r;\n        r.gmin = next_gmin;\n        r.gidx = next_gidx;\n        return r;\n    }\n}\n')


def mutate(source,old,new):
    a=source.index('static int zbm_dp_literals(');b=source.index('struct zbm_beam_node {',a)
    assert source.count(old,a,b)==1,old
    i=source.index(old,a)
    return source[:i]+new+source[i+len(old):]


def decide_text(source):
    body=decide_source(source)
    a=body.index(ROW_START);b=body.index(ROW_END,a)
    body=body[:a]+'        struct proof_dp_next nx = proof_dp_row(state, chunk_src, i, stride, gmin, prev, cur);\n\n'+body[b:]
    body=sub(body,'        gmin = next_gmin;\n        gidx = next_gidx;\n','        gmin = nx.gmin;\n        gidx = nx.gidx;\n')
    body=sub(body,'    long data_bytes = 0;\n','    long data_bytes = 0;\n    unsigned proof_prefix[ZBM_MAX_BITMAP_COUNT + 1];\n')
    body=sub(body,'zbm_decide_chunk_row(state, chunk_src)','zbm_decide_chunk_row(state, chunk_src, proof_prefix)',3)
    body=sub(body,'        memset(state->dp_ncand, 0, sizeof(state->dp_ncand));','        proof_zero_ncand(state->dp_ncand);')
    body=sub(body,'    memset(state->usecnts, 0, sizeof(state->usecnts));','    proof_zero_usecnts(state->usecnts);')
    body=sub(body,'    for(k = 0; k < state->dp_ncand[first]; ++k) {',r'''    /*@ loop invariant 0<=k<=state->dp_ncand[first] && gmin<=ZBM_DP_INF && 0<=gidx<state->dp_ncand[first];
     loop assigns k,bytecnt,gmin,gidx,prev_buf[0 .. ZBM_GREEDY_MAX_CANDS-1],
      state->dp_parent[first*state->dp_cand_stride .. first*state->dp_cand_stride+state->dp_cand_stride-1];
     loop variant state->dp_ncand[first]-k;
     */
    for(k = 0; k < state->dp_ncand[first]; ++k) {''')
    body=sub(body,'    for(i = first + 1; i < nblocks; ++i) {',r'''    /*@ loop invariant first+1<=i<=nblocks && gmin<=ZBM_DP_INF && 0<=gidx<state->dp_ncand[i-1];
     loop invariant (prev==&prev_buf[0] && cur==&cur_buf[0]) || (prev==&cur_buf[0] && cur==&prev_buf[0]);
     loop invariant \forall integer r; first+1<=r<i ==> state->dp_argmin_row[r]<state->dp_ncand[r-1];
     loop assigns i,gmin,gidx,prev,cur,prev_buf[0 .. ZBM_GREEDY_MAX_CANDS-1],cur_buf[0 .. ZBM_GREEDY_MAX_CANDS-1],
      state->dp_argmin_row[first+1 .. nblocks-1],state->dp_parent[0 .. ZBM_MAX_BITMAP_COUNT*stride-1];
     loop variant nblocks-i;
     */
    for(i = first + 1; i < nblocks; ++i) {''')
    body=sub(body,'        for(i = nblocks - 1; i > first; --i) {',r'''        /*@ loop invariant first<=i<=nblocks-1 && 0<=bk<state->dp_ncand[i];
         loop invariant \forall integer r; i<r<nblocks ==> 8<=state->dp_chosen[r]<=state->preread+8*r;
         loop assigns i,bk,state->dp_chosen[first+1 .. nblocks-1];
         loop variant i;
         */
        for(i = nblocks - 1; i > first; --i) {''')
    body=sub(body,'    for(i = first; i < nblocks; ++i) {',r'''    /*@ loop invariant first<=i<=nblocks && state->bmp_cnt==i;
     loop invariant i<nblocks ==> state->read==8*i;
     loop invariant i==nblocks ==> state->read==state->decmp_len;
     loop invariant state->src==chunk_src+state->read;
     loop invariant 0<=data_bytes<=8*i;
     loop invariant SHAPE;
     loop assigns i,bytecnt,data_bytes,state->src,state->read,state->period,state->bmp_cnt,
      state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1];
     loop variant nblocks-i;
     */
    for(i = first; i < nblocks; ++i) {'''.replace('SHAPE',SHAPE))
    return body


def lit_text(source):
    a=source.index('static int zbm_dp_literals(')
    return source[a:source.index('static long zbm_decide_chunk_dp(',a)]


def preamble(source):
    g=source[:source.index(PREFIX_END)]+PREDICATES+row_defines(source)+dp_defines(source)
    lw=literal_writer.generate(source)
    g+=lw[lw.index('/*@ logic integer consumed('):lw.index('*/',lw.index('/*@ logic integer consumed('))+3]+'\n'
    g+=r'''/*@ assigns \nothing; ensures 0 <= \result <= 8; ensures \result==pc(v); */ static uint8_t zbm_popcount8(uint8_t v);
'''
    return g+INTRINSICS+HELPERS


def generate_row(source):
    return preamble(source)+DP_LIT+'static int zbm_dp_literals(struct zbm_compress_state *state, const uint8_t *chunk_src,\n' \
        '                            int blk, uint16_t p, int *out_bytecnt, uint8_t *out_bitmap);\n'+row_fn(source)


def append_decl(source):
    g=append_bitmap.generate(source)
    pos=g.index('static void zbm_append_new_bitmap(');a=g.rfind('/*@',0,pos)
    return g[a:pos]+'static void zbm_append_new_bitmap(struct zbm_compress_state *state, uint8_t bitmap, uint16_t period);\n'


def generate_decide(source):
    g=preamble(source)+row_chunk.PREPARE+ZERO
    g+=row_chunk.DECIDE.replace('NCAND_RANGE',row_chunk.NCAND_RANGE)
    g+='static long zbm_decide_chunk_row(struct zbm_compress_state *state, const uint8_t *chunk_src, unsigned *prefix);\n'
    g+=append_decl(source)
    g+=ROW_FN+'static struct proof_dp_next proof_dp_row(struct zbm_compress_state *state, const uint8_t *chunk_src,\n' \
        '    int i, int stride, long gmin, long *prev, long *cur);\n'
    g+=DP_LIT+lit_text(source)
    g+=DECIDE+decide_text(source)
    return g


MUTANTS=[
    ('dp_no_parent_guard','(parent == ZBM_DP_FROM_MIN || parent >= state->dp_ncand[i - 1])','(parent == ZBM_DP_FROM_MIN)'),
    ('dp_no_reach_check','    if(p < 8 || (size_t)p > abs)\n        return -1;\n',''),
    ('dp_no_short_chunk','    if(nblocks - first < 3)\n        return zbm_decide_chunk_row(state, chunk_src);\n',''),
]


HDR=row_chunk.HDR
OUT=row_chunk.OUT
SNAP_SHAPE=r"""0<=state->best.bmp_cnt<=ZBM_MAX_BITMAP_COUNT &&
   8*state->best.bmp_cnt-7<=state->decmp_len<=8*state->best.bmp_cnt &&
   (\forall integer q; 0<=q<state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt<=2) &&
   (\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q]<=state->best.bmp_cnt) &&
   live_counts(&state->best.usecnts[0])"""

BUILDER=r"""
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
 BREQ
 assigns @SCRATCH,state->dest[-HDR .. state->dest_end-state->dest-1],proof_hdr_cell,TAB2_RANGE,CAND_RANGE,PARENT_RANGE;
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
"""

LOOP=r"""    /*@ loop invariant 0<=iter<=state->params.p.dp.iterations || (iter==0 && state->params.p.dp.iterations<0);
     loop invariant state->dest==\at(state->dest,LoopEntry) && state->dest_end==\at(state->dest_end,LoopEntry);
     loop invariant state->written==\at(state->written,LoopEntry) && state->read<=state->decmp_len;
     loop invariant state->dp_recording==0 && LISTS;
     loop invariant state->best_size!=0 ==> SNAP_SHAPE;
     loop assigns iter,state->src,state->read,state->period,state->bmp_cnt,state->row_mru,state->row_mru2,state->row_next_diff,
      state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],
      state->row_sh,state->row_ways,state->row_sh2,state->row_epoch,state->index_pos,state->index_live,
      state->row_tab[0 .. 262143],TAB2_RANGE,state->dp_ncand[0 .. ZBM_MAX_BITMAP_COUNT-1],
      state->dp_recording,state->dp_lists_ready,state->dp_nblocks,state->dp_argmin_row[0 .. ZBM_MAX_BITMAP_COUNT-1],
      state->dp_chosen[0 .. ZBM_MAX_BITMAP_COUNT-1],CAND_RANGE,PARENT_RANGE,
      state->dest,state->dest_end,state->written,state->meta_scratch[0 .. ZBM_META_SCRATCH_SIZE-1],
      state->top_bitmaps[0 .. ZBM_BITMAP_COUNT-1],state->bmap_num_tbl[0 .. ZBM_POSSIBLE_BMPROTS-1],
      state->bmap_nums[0 .. ZBM_MAX_BITMAP_COUNT+15],state->run_bnd[0 .. 64],state->run_long[0 .. 64],
      state->is_top_estimate[0 .. ZBM_POSSIBLE_BMPROTS-1],state->best_size,state->best;
     loop variant state->params.p.dp.iterations-iter;
     */
"""


def builder_text(source):
    a=source.index('static int zbm_build_compressed_chunk_dp(')
    body=source[a:source.index('static int zbm_build_compressed_chunk_beam(',a)]
    body=sub(body,'    hdr = (struct zbm_cmp_chunk_hdr *)state->dest;','    hdr = proof_hdr_at(state->dest);')
    body=sub(body,'    memset(state->is_top_estimate, 0, sizeof(state->is_top_estimate));','    proof_zero_top(state->is_top_estimate);')
    body=sub(body,'    int iter;\n','    int iter;\n    unsigned proof_prefix[ZBM_MAX_BITMAP_COUNT + 1];\n')
    body=sub(body,'    for(iter = 0; iter < state->params.p.dp.iterations; ++iter) {',
             LOOP.replace('LISTS',LISTS).replace('SNAP_SHAPE',SNAP_SHAPE).replace('TAB2_RANGE',TAB2_RANGE)
             .replace('CAND_RANGE',CAND_RANGE).replace('PARENT_RANGE',PARENT_RANGE)+
             '    for(iter = 0; iter < state->params.p.dp.iterations; ++iter) {')
    body=sub(body,'        int err = zbm_emit_literals(state, chunk_src, -1);',
             '        int err;\n\n        proof_literal_prefix(state->bitmaps, state->bmp_cnt, proof_prefix);\n'
             '        err = zbm_emit_literals(state, chunk_src, -1, proof_prefix);')
    return body


def decl_of(text,signature):
    pos=text.index(signature);a=text.rfind('/*@',0,pos);end=text.index(')',pos)
    return text[a:pos]+text[pos:end+1].replace('static ','',1)+';\n'


def generate_builder(source,mutant=None):
    if mutant:
        a=source.index('static int zbm_build_compressed_chunk_dp(')
        i=source.index(mutant[0],a)
        source=source[:i]+mutant[1]+source[i+len(mutant[0]):]
    g=preamble(source)+row_chunk.LIT+row_chunk.PREPARE+row_chunk.HDR_MODEL
    g+=DECIDE+'static long zbm_decide_chunk_dp(struct zbm_compress_state *state, const uint8_t *chunk_src);\n'
    sv=snapshot_values.generate(source)
    g+=decl_of(sv,'static void zbm_snapshot_save(')+decl_of(sv,'static void zbm_snapshot_restore(')
    st=score_trial.generate(source)
    g+=decl_of(st,'static size_t zbm_score_trial(')
    g+='static const uint8_t zbm_pack_row[256][16];\n'
    g+=row_chunk.contract_of(literal_writer.generate(source),'static int zbm_emit_literals(')
    g+=row_chunk.contract_of(build_metadata.generate(source),'static int zbm_build_metadata(')
    breq=DP_REQ.replace('chunk_src','state->src').strip()
    breq=breq.replace(LISTS.replace('chunk_src','state->src'),'\\true')
    g+=BUILDER.replace('@SCRATCH',SCRATCH).replace('BREQ',breq).replace('OUT',OUT).replace('HDR',HDR).replace('BUF',BUF) \
        .replace('BOUND',row_chunk.BOUND).replace('TAB2_RANGE',TAB2_RANGE).replace('CAND_RANGE',CAND_RANGE) \
        .replace('PARENT_RANGE',PARENT_RANGE)+builder_text(source)
    return g


BUILDER_MUTANTS=[
    ('dp_builder_no_room_check','    if(sizeof(*hdr) > (size_t)(state->dest_end - state->dest))\n        return ZBM_CANT_COMPRESS;\n',''),
    ('dp_builder_no_best_check','    if(state->best_size == 0)\n        return ZBM_CANT_COMPRESS;\n\n',''),
]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--only',choices=('row','decide','builder'))
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-dp');output.mkdir(parents=True,exist_ok=True)
    targets=[('dp_row',lambda: generate_row(source),['proof_dp_row']),
             ('dp_decide',lambda: generate_decide(source),['zbm_dp_literals','zbm_decide_chunk_dp']),
             ('dp_builder',lambda: generate_builder(source),['zbm_build_compressed_chunk_dp'])]
    for name,gen,funcs in targets:
        if args.only and not name.endswith(args.only):
            continue
        g=gen()
        if args.emit:
            (output/(name+'.c')).write_text(g)
            continue
        verify(name,g,output,funcs,1,split=True,allowed_warnings=POINTER_FRAMES)
    if args.mutants and not args.emit:
        for tag,old,new in MUTANTS:
            verify(tag,generate_decide(mutate(source,old,new)),output,['zbm_dp_literals','zbm_decide_chunk_dp'],50,False,
                   split=True,allowed_warnings=POINTER_FRAMES)

if __name__=='__main__':
    main()
