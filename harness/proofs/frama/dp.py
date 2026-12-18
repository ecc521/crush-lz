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
from rewrite_check import Rewrite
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
/*@ requires a0<=a7 && a1<=a7 && a2<=a7 && a3<=a7 && a4<=a7 && a5<=a7 && a6<=a7;
 assigns \nothing;
 ensures \forall integer l; 0<=l<8 ==> \result.v[l]<=a7;
*/
static uint16x8_t proof_v8u16(uint16_t a0, uint16_t a1, uint16_t a2, uint16_t a3,
                              uint16_t a4, uint16_t a5, uint16_t a6, uint16_t a7)
{
    uint16x8_t r;
    r.v[0] = a0; r.v[1] = a1; r.v[2] = a2; r.v[3] = a3;
    r.v[4] = a4; r.v[5] = a5; r.v[6] = a6; r.v[7] = a7;
    /*@ assert \forall integer l; 0<=l<8 ==> r.v[l]<=a7; */
    return r;
}
#undef ZBM_V8U16
#define ZBM_V8U16(a0,a1,a2,a3,a4,a5,a6,a7) proof_v8u16((a0),(a1),(a2),(a3),(a4),(a5),(a6),(a7))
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
 requires \object_pointer(state->buf_base) && \valid_read(BUF) && \separated(state,BUF);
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

ROW_STRUCT='struct proof_dp_next { long gmin; int gidx; };\n'
ROW_FN=r'''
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
 requires state->read<=state->decmp_len && state->src==chunk_src+state->read;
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
 ensures state->read<=state->decmp_len && state->src==chunk_src+state->read;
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


# The replacements the generators perform on shipping text, recorded per
# generated function so that wp_common can check each generated body against
# the shipping text with exactly these edits (rewrite_check.Rewrite).
SUBS={}
SECTION=['']


def section(name):
    SECTION[0]=name
    SUBS[name]=[]


def sub(text,old,new,count=1):
    assert text.count(old)==count,(old,text.count(old))
    SUBS.setdefault(SECTION[0],[]).append((old,new))
    return text.replace(old,new)


def rename(text):
    SUBS.setdefault(SECTION[0],[]).append((r'\b(v[a-z0-9_]+)\(',r'P_\1(','re'))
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
STAY2_START='                if(stride <= 8) {\n                    uint16x8_t eq0 ='
STAY2_END='\n\n                if(stay_best0 < ZBM_DP_INF'
STAY1_START='                if(stride <= 8) {\n                    uint16x8_t eq ='
STAY1_END='\n\n                if(stay_best < ZBM_DP_INF'

STAY_REQ=r'''struct proof_dp_stay2 { long stay_best0, stay_best1; int parent0, parent1; };
struct proof_dp_stay1 { long stay_best; int parent; };
/*@ requires 1<=stride<=255 && 1<=npp<=stride;
 requires \valid_read(prev_cands+(0 .. npp-1)) && \valid_read(prev+(0 .. ZBM_GREEDY_MAX_CANDS-1));
 requires \forall integer l; 0<=l<8 ==> act0.v[l]<=8 && act1.v[l]<=16 && act2.v[l]<=24 && act3.v[l]<=32;
 assigns \nothing;
 ensures \result.parent0==ZBM_DP_FROM_MIN || 0<=\result.parent0<ZBM_GREEDY_MAX_CANDS;
 ensures \result.parent1==ZBM_DP_FROM_MIN || 0<=\result.parent1<ZBM_GREEDY_MAX_CANDS;
*/
'''
STAY1_REQ=r'''/*@ requires 1<=stride<=255 && 1<=npp<=stride;
 requires \valid_read(prev_cands+(0 .. npp-1)) && \valid_read(prev+(0 .. ZBM_GREEDY_MAX_CANDS-1));
 requires \forall integer l; 0<=l<8 ==> act0.v[l]<=8 && act1.v[l]<=16 && act2.v[l]<=24 && act3.v[l]<=32;
 assigns \nothing;
 ensures \result.parent==ZBM_DP_FROM_MIN || 0<=\result.parent<ZBM_GREEDY_MAX_CANDS;
*/
'''
STAY_PARAMS=('int stride, int npp, const uint16_t *prev_cands, const long *prev, uint16_t p0, uint16_t p1, '
             'uint16x8_t pc0, uint16x8_t pc1, uint16x8_t pc2, uint16x8_t pc3, '
             'uint16x8_t act0, uint16x8_t act1, uint16x8_t act2, uint16x8_t act3')
STAY2_CALL='stride, npp, prev_cands, prev, p0, p1, pc0, pc1, pc2, pc3, act0, act1, act2, act3'
STAY1_PARAMS=('int stride, int npp, const uint16_t *prev_cands, const long *prev, uint16_t p, '
              'uint16x8_t pc0, uint16x8_t pc1, uint16x8_t pc2, uint16x8_t pc3, '
              'uint16x8_t act0, uint16x8_t act1, uint16x8_t act2, uint16x8_t act3')
STAY1_CALL='stride, npp, prev_cands, prev, p, pc0, pc1, pc2, pc3, act0, act1, act2, act3'
PC_UNINIT='        uint16x8_t pc0, pc1, pc2, pc3;\n        uint16x8_t act0, act1, act2, act3;\n'
PC_INIT=('        uint16x8_t pc0 = vdupq_n_u16(0), pc1 = vdupq_n_u16(0), pc2 = vdupq_n_u16(0), pc3 = vdupq_n_u16(0);\n'
         '        uint16x8_t act0 = vdupq_n_u16(0), act1 = vdupq_n_u16(0), act2 = vdupq_n_u16(0), act3 = vdupq_n_u16(0);\n')


def stay_j_annot(text,v):
    return sub(text,f'''                    for(j = 0; j < npp; ++j) {{
                        if(prev_cands[j] == p{v}) {{''',f'''                    /*@ loop invariant 0<=j<=npp && stay_best{v}<=ZBM_DP_INF && (parent{v}==ZBM_DP_FROM_MIN || 0<=parent{v}<npp);
                     loop assigns j,stay_best{v},parent{v};
                     loop variant npp-j;
                     */
                    for(j = 0; j < npp; ++j) {{
                        if(prev_cands[j] == p{v}) {{''')


ROW8_START='            for(k = 0; k + 1 < np; k += 2) {\n'
ROW8_END='        } else {\n            for(k = 0; k < np; ++k) {\n'
ROWT_START='            for(k = 0; k < np; ++k) {\n'
ROWT_PIECE_END='        }\n\n        state->dp_argmin_row[i]'
ROWT_END='\n        }\n\n'

ROW_BRANCH_REQ=r'''/*@ requires \valid_read(state);
 GEOM
 requires 1<=i<ZBM_MAX_BITMAP_COUNT && @BOUND;
 requires stride==state->dp_cand_stride && 1<=stride<=255 && 1<=np<=stride && 1<=npp<=stride;
 requires np==state->dp_ncand[i] && npp==state->dp_ncand[i-1];
 requires \forall integer q; 0<=q<np ==> 8<=cands[q]<=state->preread+8*i;
 requires is_top==&state->is_top_estimate[0];
 requires \valid_read(cands+(0 .. np-1)) && \valid_read(prev_cands+(0 .. npp-1)) && \valid(parents+(0 .. np-1));
 requires \valid_read(prev+(0 .. ZBM_GREEDY_MAX_CANDS-1)) && \valid(cur+(0 .. ZBM_GREEDY_MAX_CANDS-1));
 requires \separated(parents+(0 .. stride-1),cur+(0 .. ZBM_GREEDY_MAX_CANDS-1),cands+(0 .. np-1),prev_cands+(0 .. npp-1),prev+(0 .. ZBM_GREEDY_MAX_CANDS-1),state,BUF);
 requires gmin<=ZBM_DP_INF;@CURR
 requires \forall integer l; 0<=l<8 ==> act0.v[l]<=8 && act1.v[l]<=16 && act2.v[l]<=24 && act3.v[l]<=32;
 assigns cur[0 .. ZBM_GREEDY_MAX_CANDS-1],parents[0 .. np-1];
 ensures \result.gmin<=ZBM_DP_INF && 0<=\result.gidx<np;
*/
'''.replace('GEOM',GEOM.strip()).replace('BUF',BUF)

ROW8_REQ=ROW_BRANCH_REQ.replace('@BOUND','8*i+8<=state->decmp_len').replace('@CURR','\n requires curr==chunk_src+8*i;')
ROWT_REQ=ROW_BRANCH_REQ.replace('@BOUND','8*i<state->decmp_len').replace('@CURR','')
ROW8_CALL='state, chunk_src, i, stride, np, npp, gmin, curr, needle, prev_cands, cands, prev, cur, is_top, parents, pc0, pc1, pc2, pc3, act0, act1, act2, act3'
ROW8_PARAMS=('struct zbm_compress_state *state, const uint8_t *chunk_src, int i, int stride, int np, int npp, long gmin, '
             'const uint8_t *curr, uint64_t needle, const uint16_t *prev_cands, const uint16_t *cands, const long *prev, long *cur, '
             'const uint8_t *is_top, uint8_t *parents, '
             'uint16x8_t pc0, uint16x8_t pc1, uint16x8_t pc2, uint16x8_t pc3, '
             'uint16x8_t act0, uint16x8_t act1, uint16x8_t act2, uint16x8_t act3')
ROWT_CALL='state, chunk_src, i, stride, np, npp, gmin, prev_cands, cands, prev, cur, is_top, parents, pc0, pc1, pc2, pc3, act0, act1, act2, act3'
ROWT_PARAMS=('struct zbm_compress_state *state, const uint8_t *chunk_src, int i, int stride, int np, int npp, long gmin, '
             'const uint16_t *prev_cands, const uint16_t *cands, const long *prev, long *cur, '
             'const uint8_t *is_top, uint8_t *parents, '
             'uint16x8_t pc0, uint16x8_t pc1, uint16x8_t pc2, uint16x8_t pc3, '
             'uint16x8_t act0, uint16x8_t act1, uint16x8_t act2, uint16x8_t act3')


def row_fn(source):
    body=decide_source(source)
    a=body.index(ROW_START);b=body.index(ROW_END,a)
    row_raw=body[a:b]

    s2a=row_raw.index(STAY2_START);s2b=row_raw.index(STAY2_END,s2a)
    section('proof_dp_stay2')
    stay2=stay_j_annot(stay_j_annot(row_raw[s2a:s2b],'0'),'1')
    stay2_fn=(STAY_REQ+f'static struct proof_dp_stay2 proof_dp_stay2({STAY_PARAMS})\n'
              '{\n    long stay_best0 = ZBM_DP_INF, stay_best1 = ZBM_DP_INF;\n'
              '    int j, parent0 = ZBM_DP_FROM_MIN, parent1 = ZBM_DP_FROM_MIN;\n'
              +rename(stay2)+
              '\n    {\n        struct proof_dp_stay2 r = { stay_best0, stay_best1, parent0, parent1 };\n'
              '        return r;\n    }\n}\n\n')

    s1a=row_raw.index(STAY1_START);s1b=row_raw.index(STAY1_END,s1a)
    section('proof_dp_stay1')
    stay1=stay_j_annot(row_raw[s1a:s1b],'')
    stay1_fn=(STAY1_REQ+f'static struct proof_dp_stay1 proof_dp_stay1({STAY1_PARAMS})\n'
              '{\n    long stay_best = ZBM_DP_INF;\n'
              '    int j, parent = ZBM_DP_FROM_MIN;\n'
              +rename(stay1)+
              '\n    {\n        struct proof_dp_stay1 r = { stay_best, parent };\n'
              '        return r;\n    }\n}\n\n')

    c2=f'                {{ struct proof_dp_stay2 st = proof_dp_stay2({STAY2_CALL}); stay_best0 = st.stay_best0; stay_best1 = st.stay_best1; parent0 = st.parent0; parent1 = st.parent1; }}'
    c1=f'                {{ struct proof_dp_stay1 st = proof_dp_stay1({STAY1_CALL}); stay_best = st.stay_best; parent = st.parent; }}'

    r8a=row_raw.index(ROW8_START);r8b=row_raw.index(ROW8_END,r8a)
    section('proof_dp_row8')
    row8_src=row_raw[r8a:r8b]
    row8=row8_src.replace(row_raw[s2a:s2b],c2)
    s1_raw=row_raw[s1a:s1b]
    assert row8.count(s1_raw)==1
    row8=row8.replace(s1_raw,c1)
    row8=sub(row8,'                uint16_t p1 = cands[k + 1];\n',
             '                uint16_t p1 = cands[k + 1];\n'
             '                /*@ assert 8<=p0<=state->preread+8*i && 8<=p1<=state->preread+8*i; */\n')
    row8=sub(row8,'            if(k < np) {\n                uint16_t p = cands[k];\n',
             '            if(k < np) {\n                uint16_t p = cands[k];\n'
             '                /*@ assert 8<=p<=state->preread+8*i; */\n')
    row8=sub(row8,'            for(k = 0; k + 1 < np; k += 2) {',r'''            /*@ loop invariant 0<=k<=np && next_gmin<=ZBM_DP_INF && 0<=next_gidx<np;
             loop invariant state->preread==\at(state->preread,Pre);
             loop invariant \forall integer q; 0<=q<np ==> cands[q]==\at(cands[q],Pre) && 8<=cands[q]<=state->preread+8*i;
             loop assigns k,next_gmin,next_gidx,cur[0 .. ZBM_GREEDY_MAX_CANDS-1],parents[0 .. np-1];
             loop variant np-k;
             */
            for(k = 0; k + 1 < np; k += 2) {''')
    row8_fn=(ROW8_REQ+f'static struct proof_dp_next proof_dp_row8({ROW8_PARAMS})\n'
             '{\n    long next_gmin = ZBM_DP_INF;\n    int k, next_gidx = 0;\n'
             +row8+
             '    {\n        struct proof_dp_next r;\n        r.gmin = next_gmin;\n        r.gidx = next_gidx;\n        return r;\n    }\n}\n\n')

    rta=row_raw.index(ROWT_START,r8b)
    section('proof_dp_row_tail')
    rowt_src=row_raw[rta:row_raw.index(ROWT_END,rta)+1]
    assert rowt_src.count(s1_raw)==1
    rowt=rowt_src.replace(s1_raw,c1)
    rowt=sub(rowt,'                uint16_t p = cands[k];\n',
             '                uint16_t p = cands[k];\n'
             '                /*@ assert 8<=p<=state->preread+8*i; */\n')
    rowt=sub(rowt,'            for(k = 0; k < np; ++k) {',r'''            /*@ loop invariant 0<=k<=np && next_gmin<=ZBM_DP_INF && 0<=next_gidx<np;
             loop invariant state->preread==\at(state->preread,Pre);
             loop invariant \forall integer q; 0<=q<np ==> cands[q]==\at(cands[q],Pre) && 8<=cands[q]<=state->preread+8*i;
             loop assigns k,bytecnt,next_gmin,next_gidx,cur[0 .. ZBM_GREEDY_MAX_CANDS-1],parents[0 .. np-1];
             loop variant np-k;
             */
            for(k = 0; k < np; ++k) {''')
    rowt_fn=(ROWT_REQ+f'static struct proof_dp_next proof_dp_row_tail({ROWT_PARAMS})\n'
             '{\n    long next_gmin = ZBM_DP_INF;\n    int k, bytecnt, next_gidx = 0;\n'
             +rowt+
             '    {\n        struct proof_dp_next r;\n        r.gmin = next_gmin;\n        r.gidx = next_gidx;\n        return r;\n    }\n}\n\n')

    section('proof_dp_row')
    row=row_raw
    call8=f'            return proof_dp_row8({ROW8_CALL});\n'
    callt=f'            return proof_dp_row_tail({ROWT_CALL});'
    assert row.count(row8_src)==1 and row.count(rowt_src)==1
    row=row.replace(row8_src,call8).replace(rowt_src,callt+'\n')
    row=sub(row,PC_UNINIT,PC_INIT)
    row=sub(row,ROW_START,ROW_START+
            '        proof_dp_room(i, ZBM_MAX_BITMAP_COUNT, stride);\n'
            '        proof_dp_room(i - 1, ZBM_MAX_BITMAP_COUNT, stride);\n'
            '        /*@ assert 0<=i*stride && i*stride+stride<=ZBM_MAX_BITMAP_COUNT*stride; */\n'
            '        /*@ assert 0<=(i-1)*stride && (i-1)*stride+stride<=ZBM_MAX_BITMAP_COUNT*stride; */\n'
            '        /*@ assert 0<=i<=ZBM_MAX_BITMAP_COUNT && 1<=stride<=255 && (size_t)i==i && (size_t)(i-1)==i-1 && (size_t)stride==stride && 0<=(i-1)*stride<=4096*255 && 0<=i*stride<=4096*255; */\n'
            '        /*@ assert (size_t)i*(size_t)stride==i*stride && (size_t)(i-1)*(size_t)stride==(i-1)*stride; */\n'
            '        /*@ assert 1<=np<=stride && 1<=npp<=stride; */\n'
            '        /*@ assert (i-1)*stride+npp<=ZBM_MAX_BITMAP_COUNT*stride && (i-1)*stride+31<ZBM_MAX_BITMAP_COUNT*stride+ZBM_DP_CAND_PAD; */\n'
            '        /*@ assert \\forall integer q; 0<=q<np ==> 0<=i*stride+q<ZBM_MAX_BITMAP_COUNT*stride && 8<=state->dp_cand[i*stride+q]<=state->preread+8*i; */\n')
    row=sub(row,'        const uint16_t *prev_cands = ZBM_DP_CAND(state, i - 1);',
            '        const uint16_t *prev_cands = ZBM_DP_CAND(state, i - 1);\n'
            '        /*@ assert prev_cands == state->dp_cand + (i - 1) * stride; */\n')
    act_checks=(
        '        /*@ assert (\\forall integer l; 0<=l<8 ==> act0.v[l]<=8) && '
        '(\\forall integer l; 0<=l<8 ==> act1.v[l]<=16) && '
        '(\\forall integer l; 0<=l<8 ==> act2.v[l]<=24) && '
        '(\\forall integer l; 0<=l<8 ==> act3.v[l]<=32); */\n'
    )
    row=sub(row,'        const uint16_t *cands = ZBM_DP_CAND(state, i);',
            act_checks+
            '        const uint16_t *cands = ZBM_DP_CAND(state, i);\n'
            '        /*@ assert cands == state->dp_cand + i * stride; */\n'
            '        /*@ assert \\forall integer q; 0<=q<np ==> 0<=i*stride+q && i*stride+q<ZBM_MAX_BITMAP_COUNT*stride && cands[q]==state->dp_cand[i*stride+q] && 8<=cands[q]<=state->preread+8*i; */\n')
    row=sub(row,'\n        long next_gmin = ZBM_DP_INF;\n        int next_gidx = 0;\n','\n')
    row=rename(row)
    room='/*@ requires 0<=b<m && 0<=s; assigns \\nothing; ensures 0<=b*s && b*s+s<=m*s; */\n' \
         'static void proof_dp_room(int b,int m,int s) { }\n\n'
    return (stay2_fn+stay1_fn+ROW_STRUCT+row8_fn+rowt_fn+room+ROW_FN+
            'static struct proof_dp_next proof_dp_row(struct zbm_compress_state *state, const uint8_t *chunk_src,\n'
            '    int i, int stride, long gmin, long *prev, long *cur)\n{\n'+row+
            '}\n')


def mutate(source,old,new):
    a=source.index('static int zbm_dp_literals(');b=source.index('struct zbm_beam_node {',a)
    assert source.count(old,a,b)==1,old
    i=source.index(old,a)
    return source[:i]+new+source[i+len(old):]


def decide_text(source):
    section('zbm_decide_chunk_dp')
    body=decide_source(source)
    a=body.index(ROW_START);b=body.index(ROW_END,a)
    body=body[:a]+'        struct proof_dp_next nx = proof_dp_row(state, chunk_src, i, stride, gmin, prev, cur);\n\n'+body[b:]
    body=sub(body,'        gmin = next_gmin;\n        gidx = next_gidx;\n','        gmin = nx.gmin;\n        gidx = nx.gidx;\n')
    body=sub(body,'    long data_bytes = 0;\n','    long data_bytes = 0;\n    unsigned proof_prefix[ZBM_MAX_BITMAP_COUNT + 1];\n')
    body=sub(body,'zbm_decide_chunk_row(state, chunk_src)','zbm_decide_chunk_row(state, chunk_src, proof_prefix)',3)
    body=sub(body,'        memset(state->dp_ncand, 0, sizeof(state->dp_ncand));','        proof_zero_ncand(state->dp_ncand);')
    body=sub(body,'    memset(state->usecnts, 0, sizeof(state->usecnts));','    proof_zero_usecnts(state->usecnts);')
    body=sub(body,'    for(k = 0; k < state->dp_ncand[first]; ++k) {',r'''    /*@ assert LISTS; */
    /*@ loop invariant 0<=k<=state->dp_ncand[first] && gmin<=ZBM_DP_INF && 0<=gidx<state->dp_ncand[first];
     loop assigns k,bytecnt,gmin,gidx,prev_buf[0 .. ZBM_GREEDY_MAX_CANDS-1],
      state->dp_parent[first*state->dp_cand_stride .. first*state->dp_cand_stride+state->dp_cand_stride-1];
     loop variant state->dp_ncand[first]-k;
     */
    for(k = 0; k < state->dp_ncand[first]; ++k) {'''.replace('LISTS',LISTS))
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
    body=sub(body,'    for(i = first; i < nblocks; ++i) {',r'''    /*@ assert LISTS; */
    /*@ loop invariant first<=i<=nblocks && state->bmp_cnt==i;
     loop invariant i<nblocks ==> state->read==8*i;
     loop invariant i==nblocks ==> state->read==state->decmp_len;
     loop invariant state->src==chunk_src+state->read;
     loop invariant 0<=data_bytes<=8*i;
     loop invariant SHAPE;
     loop assigns i,bytecnt,data_bytes,state->src,state->read,state->period,state->bmp_cnt,
      state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1];
     loop variant nblocks-i;
     */
    for(i = first; i < nblocks; ++i) {'''.replace('SHAPE',SHAPE).replace('LISTS',LISTS))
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
    g+=ROW_STRUCT+ROW_FN+'static struct proof_dp_next proof_dp_row(struct zbm_compress_state *state, const uint8_t *chunk_src,\n' \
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
 requires 1<=state->decmp_len;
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
     loop invariant state->params.p.dp.iterations==\at(state->params.p.dp.iterations,LoopEntry);
     loop invariant state->dest==\at(state->dest,LoopEntry) && state->dest_end==\at(state->dest_end,LoopEntry);
     loop invariant state->written==\at(state->written,LoopEntry) && state->read<=state->decmp_len && state->src==chunk_src+state->read;
     loop invariant state->dp_recording==0;
     loop invariant LISTS;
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
    section('zbm_build_compressed_chunk_dp')
    a=source.index('static int zbm_build_compressed_chunk_dp(')
    body=source[a:source.index('static int zbm_build_compressed_chunk_beam(',a)]
    body=sub(body,'    hdr = (struct zbm_cmp_chunk_hdr *)state->dest;','    hdr = proof_hdr_at(state->dest);')
    body=sub(body,'    memset(state->is_top_estimate, 0, sizeof(state->is_top_estimate));','    proof_zero_top(state->is_top_estimate);')
    body=sub(body,'    int iter;\n','    int iter;\n    unsigned proof_prefix[ZBM_MAX_BITMAP_COUNT + 1];\n')
    body=sub(body,'    for(iter = 0; iter < state->params.p.dp.iterations; ++iter) {',
             LOOP.replace('LISTS',LISTS).replace('SNAP_SHAPE',SNAP_SHAPE).replace('TAB2_RANGE',TAB2_RANGE)
             .replace('CAND_RANGE',CAND_RANGE).replace('PARENT_RANGE',PARENT_RANGE)+
             '    for(iter = 0; iter < state->params.p.dp.iterations; ++iter) {')
    body=sub(body,'        zbm_snapshot_save(state, &candidate);',
             '        /*@ assert state->best_size==\\at(state->best_size,LoopCurrent) && state->best.bmp_cnt==\\at(state->best.bmp_cnt,LoopCurrent) && state->decmp_len==\\at(state->decmp_len,LoopCurrent); */\n'
             '        /*@ assert state->best_size!=0 ==> (\\forall integer q; 0<=q<state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt==\\at(state->best.bitmaps[q].period_bytecnt,LoopCurrent)); */\n'
             '        /*@ assert state->best_size!=0 ==> (\\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q]==\\at(state->best.usecnts[q],LoopCurrent)); */\n'
             '        /*@ assert state->best_size!=0 ==> SNAP_SHAPE; */\n'
             '        /*@ assert state->written==\\at(state->written,LoopEntry) && state->read<=state->decmp_len && state->src==chunk_src+state->read; */\n'
             '        /*@ assert state->dp_recording==0 && LISTS; */\n'
             '        zbm_snapshot_save(state, &candidate);\n'
             '        /*@ assert 0<=candidate.bmp_cnt<=ZBM_MAX_BITMAP_COUNT && 8*candidate.bmp_cnt-7<=state->decmp_len<=8*candidate.bmp_cnt; */\n'
             '        /*@ assert (\\forall integer q; 0<=q<candidate.bmp_cnt ==> candidate.bitmaps[q].period_bytecnt<=2) && (\\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> candidate.usecnts[q]<=candidate.bmp_cnt) && live_counts(&candidate.usecnts[0]); */\n'
             '        /*@ ghost proof_pre_score: ; */'.replace('LISTS',LISTS).replace('SNAP_SHAPE',SNAP_SHAPE))
    body=sub(body,'        if(total != 0 && (state->best_size == 0 || total < state->best_size)) {',
             '        /*@ assert state->best_size==\\at(state->best_size,LoopCurrent) && state->best.bmp_cnt==\\at(state->best.bmp_cnt,LoopCurrent) && state->decmp_len==\\at(state->decmp_len,LoopCurrent); */\n'
             '        /*@ assert state->best_size!=0 ==> (\\forall integer q; 0<=q<state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt==\\at(state->best.bitmaps[q].period_bytecnt,LoopCurrent)); */\n'
             '        /*@ assert state->best_size!=0 ==> (\\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q]==\\at(state->best.usecnts[q],LoopCurrent)); */\n'
             '        /*@ assert state->best_size!=0 ==> SNAP_SHAPE; */\n'
             '        /*@ assert state->written==\\at(state->written,LoopEntry) && state->read<=state->decmp_len && state->src==chunk_src+state->read; */\n'
             '        /*@ assert state->dp_lists_ready ==> (state->dp_cand==\\at(state->dp_cand,proof_pre_score) && state->dp_cand_stride==\\at(state->dp_cand_stride,proof_pre_score) && state->preread==\\at(state->preread,proof_pre_score) && state->dp_nblocks==\\at(state->dp_nblocks,proof_pre_score) && (\\forall integer b; 0<=b<ZBM_MAX_BITMAP_COUNT ==> state->dp_ncand[b]==\\at(state->dp_ncand[b],proof_pre_score))); */\n'
             '        /*@ assert state->dp_lists_ready ==> (\\forall integer k; 0<=k<ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride ==> state->dp_cand[k]==\\at(state->dp_cand[k],proof_pre_score)); */\n'
             '        /*@ assert LISTS; */\n'
             '        /*@ assert (\\forall integer q; 0<=q<candidate.bmp_cnt ==> candidate.bitmaps[q].period_bytecnt==\\at(candidate.bitmaps[q].period_bytecnt,proof_pre_score)) && (\\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> candidate.usecnts[q]==\\at(candidate.usecnts[q],proof_pre_score)); */\n'
             '        /*@ assert 0<=candidate.bmp_cnt<=ZBM_MAX_BITMAP_COUNT && 8*candidate.bmp_cnt-7<=state->decmp_len<=8*candidate.bmp_cnt; */\n'
             '        /*@ assert (\\forall integer q; 0<=q<candidate.bmp_cnt ==> candidate.bitmaps[q].period_bytecnt<=2) && (\\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> candidate.usecnts[q]<=candidate.bmp_cnt) && (\\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS && q%4==3 ==> candidate.usecnts[q]==0) && live_counts(&candidate.usecnts[0]); */\n'
             '        if(total != 0 && (state->best_size == 0 || total < state->best_size)) {'.replace('LISTS',LISTS).replace('SNAP_SHAPE',SNAP_SHAPE))
    body=sub(body,'            state->best = candidate;',
             '            /*@ ghost proof_pre_copy: ; */\n'
             '            proof_copy_snap(&state->best, &candidate);\n'
             '            /*@ assert state->best_size!=0 && 0<=state->best.bmp_cnt<=ZBM_MAX_BITMAP_COUNT && 8*state->best.bmp_cnt-7<=state->decmp_len<=8*state->best.bmp_cnt; */\n'
             '            /*@ assert (\\forall integer q; 0<=q<state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt<=2) && (\\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q]<=state->best.bmp_cnt) && live_counts(&state->best.usecnts[0]); */\n'
             '            /*@ assert state->dp_lists_ready ==> (state->dp_cand==\\at(state->dp_cand,proof_pre_copy) && state->dp_cand_stride==\\at(state->dp_cand_stride,proof_pre_copy) && state->preread==\\at(state->preread,proof_pre_copy) && state->dp_nblocks==\\at(state->dp_nblocks,proof_pre_copy) && (\\forall integer b; 0<=b<ZBM_MAX_BITMAP_COUNT ==> state->dp_ncand[b]==\\at(state->dp_ncand[b],proof_pre_copy))); */\n'
             '            /*@ assert state->dp_lists_ready ==> (\\forall integer k; 0<=k<ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride ==> state->dp_cand[k]==\\at(state->dp_cand[k],proof_pre_copy)); */\n'
             '            /*@ assert state->dp_recording==0 && LISTS; */\n'
             '            /*@ assert state->written==\\at(state->written,LoopEntry) && state->read<=state->decmp_len && state->src==chunk_src+state->read; */'.replace('LISTS',LISTS))
    body=sub(body,'    zbm_snapshot_restore(state, &state->best);',
             '    /*@ assert state->decmp_len==\\at(state->decmp_len,Pre) && state->dest_end==\\at(state->dest_end,Pre) && state->dest-\\at(state->dest,Pre)==state->written-\\at(state->written,Pre); */\n'
             '    zbm_snapshot_restore(state, &state->best);')
    body=sub(body,'        int err = zbm_emit_literals(state, chunk_src, -1);',
             '        int err;\n\n        proof_literal_prefix(state->bitmaps, state->bmp_cnt, proof_prefix);\n'
             '        /*@ assert state->src_end==chunk_src+state->decmp_len && state->decmp_len==\\at(state->decmp_len,Pre) && state->dest_end==\\at(state->dest_end,Pre) && state->dest-\\at(state->dest,Pre)==state->written-\\at(state->written,Pre); */\n'
             '        err = zbm_emit_literals(state, chunk_src, -1, proof_prefix);\n'
             '        /*@ assert state->decmp_len==\\at(state->decmp_len,Pre) && state->dest_end==\\at(state->dest_end,Pre) && state->dest-\\at(state->dest,Pre)==state->written-\\at(state->written,Pre); */')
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
    g+='#define ZBM_BUILDER_ENSURES(s)\n'
    g+=r'''
/*@ requires \valid(dst) && \valid_read(src) && \separated(dst,src);
 requires 0<=src->bmp_cnt<=ZBM_MAX_BITMAP_COUNT;
 assigns dst->bmp_cnt, dst->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1], dst->periods[0 .. ZBM_MAX_BITMAP_COUNT-1], dst->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1];
 ensures dst->bmp_cnt==\old(src->bmp_cnt);
 ensures \forall integer q; 0<=q<\old(src->bmp_cnt) ==>
   dst->bitmaps[q].bitmap==\old(src->bitmaps[q].bitmap) &&
   dst->bitmaps[q].period_bytecnt==\old(src->bitmaps[q].period_bytecnt) &&
   dst->periods[q]==\old(src->periods[q]);
 ensures \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> dst->usecnts[q]==\old(src->usecnts[q]);
*/
static void proof_copy_snap(struct zbm_bitmap_snapshot *dst, const struct zbm_bitmap_snapshot *src)
{
    int q;
    dst->bmp_cnt = src->bmp_cnt;
    /*@ loop invariant 0<=q<=src->bmp_cnt;
     loop invariant \forall integer r; 0<=r<q ==>
       dst->bitmaps[r].bitmap==src->bitmaps[r].bitmap &&
       dst->bitmaps[r].period_bytecnt==src->bitmaps[r].period_bytecnt &&
       dst->periods[r]==src->periods[r];
     loop assigns q, dst->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1], dst->periods[0 .. ZBM_MAX_BITMAP_COUNT-1];
     loop variant src->bmp_cnt-q;
    */
    for(q = 0; q < src->bmp_cnt; ++q) {
        dst->bitmaps[q] = src->bitmaps[q];
        dst->periods[q] = src->periods[q];
    }
    /*@ loop invariant 0<=q<=ZBM_POSSIBLE_BMPROTS;
     loop invariant \forall integer r; 0<=r<q ==> dst->usecnts[r]==src->usecnts[r];
     loop assigns q, dst->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1];
     loop variant ZBM_POSSIBLE_BMPROTS-q;
    */
    for(q = 0; q < ZBM_POSSIBLE_BMPROTS; ++q)
        dst->usecnts[q] = src->usecnts[q];
}
'''
    g+=BUILDER.replace('@SCRATCH',SCRATCH).replace('BREQ',breq).replace('OUT',OUT).replace('HDR',HDR).replace('BUF',BUF) \
        .replace('BOUND',row_chunk.BOUND).replace('TAB2_RANGE',TAB2_RANGE).replace('CAND_RANGE',CAND_RANGE) \
        .replace('PARENT_RANGE',PARENT_RANGE)+builder_text(source)
    return g


BUILDER_MUTANTS=[
    ('dp_builder_no_room_check','    if(sizeof(*hdr) > (size_t)(state->dest_end - state->dest))\n        return ZBM_CANT_COMPRESS;\n',''),
    ('dp_builder_no_best_check','    if(state->best_size == 0)\n        return ZBM_CANT_COMPRESS;\n\n',''),
]


def declared_rewrites(name):
    """Rewrites for the shipping functions a target edits, from the recorded edits."""
    out={}
    if name=='dp_row':
        c2=f'{{ struct proof_dp_stay2 st = proof_dp_stay2({STAY2_CALL}); stay_best0 = st.stay_best0; stay_best1 = st.stay_best1; parent0 = st.parent0; parent1 = st.parent1; }}'
        c1=f'{{ struct proof_dp_stay1 st = proof_dp_stay1({STAY1_CALL}); stay_best = st.stay_best; parent = st.parent; }}'
        call8=f'return proof_dp_row8({ROW8_CALL});'
        callt=f'return proof_dp_row_tail({ROWT_CALL});'
        out['proof_dp_stay2']=Rewrite('the two-candidate stay lookup of proof_dp_row as its own function; NEON intrinsics are renamed to portable-type contracts',
            source='zbm_decide_chunk_dp',piece=(STAY2_START,STAY2_END),
            before='{ long stay_best0 = ZBM_DP_INF, stay_best1 = ZBM_DP_INF; int j, parent0 = ZBM_DP_FROM_MIN, parent1 = ZBM_DP_FROM_MIN;',
            after='{ struct proof_dp_stay2 r = { stay_best0, stay_best1, parent0, parent1 }; return r; } }',
            subs=list(SUBS.get('proof_dp_stay2',[])))
        out['proof_dp_stay1']=Rewrite('the single-candidate stay lookup of proof_dp_row as its own function; NEON intrinsics are renamed to portable-type contracts',
            source='zbm_decide_chunk_dp',piece=(STAY1_START,STAY1_END),
            before='{ long stay_best = ZBM_DP_INF; int j, parent = ZBM_DP_FROM_MIN;',
            after='{ struct proof_dp_stay1 r = { stay_best, parent }; return r; } }',
            subs=list(SUBS.get('proof_dp_stay1',[])))
        out['proof_dp_row8']=Rewrite('the full-8-byte row recurrence loop of proof_dp_row as its own function, with stay lookups through proof_dp_stay2/proof_dp_stay1',
            source='zbm_decide_chunk_dp',piece=(ROW8_START,ROW8_END),
            before='{ long next_gmin = ZBM_DP_INF; int k, next_gidx = 0;',
            after='{ struct proof_dp_next r; r.gmin = next_gmin; r.gidx = next_gidx; return r; } }',
            subs=[('cut',STAY2_START,STAY2_END,c2),('cut',STAY1_START,STAY1_END,c1)]+list(SUBS.get('proof_dp_row8',[])))
        out['proof_dp_row_tail']=Rewrite('the trailing-byte row recurrence loop of proof_dp_row as its own function, with stay lookup through proof_dp_stay1',
            source='zbm_decide_chunk_dp',piece=(ROWT_START,ROWT_PIECE_END),
            before='{ long next_gmin = ZBM_DP_INF; int k, bytecnt, next_gidx = 0;',
            after='{ struct proof_dp_next r; r.gmin = next_gmin; r.gidx = next_gidx; return r; } }',
            subs=[('cut',STAY1_START,STAY1_END,c1)]+list(SUBS.get('proof_dp_row_tail',[])))
        t_last='if(c < next_gmin) { next_gmin = c; next_gidx = k; }'
        out['proof_dp_row']=Rewrite('the per-row recurrence of zbm_decide_chunk_dp as its own function dispatching to proof_dp_row8 and proof_dp_row_tail; NEON intrinsics are renamed to their portable-type contracts',
            source='zbm_decide_chunk_dp',piece=(ROW_START,ROW_END),
            before='{',after='}',
            subs=[('cut',ROW8_START,ROW8_END,call8),('cut',ROWT_START,t_last,''),(t_last+'\n            }',callt)]+list(SUBS.get('proof_dp_row',[])))
    if name=='dp_decide':
        out['zbm_decide_chunk_dp']=Rewrite('zbm_decide_chunk_dp with the per-row recurrence called through proof_dp_row; memsets through '
            'footprint models; a local prefix array passed to the row decide and the literal writer as a read-only proof argument',
            subs=[('cut',ROW_START,ROW_END,'struct proof_dp_next nx = proof_dp_row(state, chunk_src, i, stride, gmin, prev, cur);')]
                 +list(SUBS.get('zbm_decide_chunk_dp',[])))
    if name=='dp_builder':
        out['zbm_build_compressed_chunk_dp']=Rewrite('header pointer and memset through contracts; a local prefix array passed to '
            'the literal writer as a read-only proof argument',subs=list(SUBS.get('zbm_build_compressed_chunk_dp',[])))
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--only',choices=('row','decide','builder'))
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-dp');output.mkdir(parents=True,exist_ok=True)
    targets=[('dp_row',lambda: generate_row(source),['proof_v8u16','proof_dp_stay2','proof_dp_stay1','proof_dp_row8','proof_dp_row_tail','proof_dp_room','proof_dp_row'],('proof_v8u16','proof_dp_room')),
             ('dp_decide',lambda: generate_decide(source),['zbm_dp_literals','zbm_decide_chunk_dp'],()),
             ('dp_builder',lambda: generate_builder(source),['proof_copy_snap','zbm_build_compressed_chunk_dp'],('proof_copy_snap',))]
    for name,gen,funcs,hf in targets:
        if args.only and not name.endswith(args.only):
            continue
        g=gen()
        if args.emit:
            (output/(name+'.c')).write_text(g)
            continue
        verify(name,g,output,funcs,1,split=True,timeout=60 if name=='dp_builder' else 30,allowed_warnings=POINTER_FRAMES,transformed=declared_rewrites(name),harness_functions=hf)
    if args.mutants and not args.emit:
        for tag,old,new in MUTANTS:
            verify(tag,generate_decide(mutate(source,old,new)),output,['zbm_dp_literals','zbm_decide_chunk_dp'],50,False,
                   split=True,allowed_warnings=POINTER_FRAMES)

if __name__=='__main__':
    main()
