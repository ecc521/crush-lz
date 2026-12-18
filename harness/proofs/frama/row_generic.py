#!/usr/bin/env python3
"""Shipping row-tier scalar block decider: zbm_decide_block_row_generic with
zbm_read_needle, zbm_load_needle_short, zbm_score_loop,
zbm_score_and_commit_candidates and zbm_nibble_extend_delta.

The commit functions are the contracts frama/commit_block.py proves. The
bucket base, pair key and popcount are contracts checked by CBMC
(zbm_encoder_row_geom, zbm_encoder_bmprot) and by frama/fast_loop.py's
popcount_table proof. zbm_row_index_range is its CBMC contract restated in
ACSL. Every candidate the decider records for the DP lies in
[8, block position] (cands_ok).
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode=True
from wp_common import POINTER_FRAMES, verify
from rewrite_check import Rewrite
from row_common import row_defines, PREFIX_END, BUF, TAB, TAB2, CAND, POS, PREDICATES, TABLES_OK, GEOMETRY, KEPT, ROW_PARAMS


HELPERS=r'''
/*@ requires \valid_read(p+(0 .. 7)); assigns \nothing; */
static uint64_t zbm_load_u64(const uint8_t *p);
/*@ assigns \nothing; ensures \result<=64; */
static unsigned zbm_diff_bits8(uint64_t x);
/*@ assigns \nothing; ensures \result<=8; */
static uint8_t zbm_diff_count_only(uint64_t x);
/*@ assigns \nothing; */
static uint8_t zbm_diff_bitmap(uint64_t x);
/* The table entry; frama/fast_loop.py proves every entry at most 8. */
/*@ assigns \nothing; ensures \result<=8; */
static uint8_t zbm_popcount8(uint8_t v);
/*@ assigns \nothing; */
static uint8_t zbm_period_floor_bitmap(uint8_t bitmap, uint16_t period, uint8_t size);
/*@ requires size<=8 && \valid_read(bytes1+(0 .. size-1)) && \valid_read(bytes2+(0 .. size-1));
 assigns \nothing;
*/
static uint8_t zbm_calculate_bitmap(const uint8_t *bytes1, const uint8_t *bytes2, uint8_t size, uint16_t period);
/*@ assigns \nothing; ensures 0<=\result<=2; */
static int zbm_period_bytecnt_for(uint16_t period, uint16_t current_period);
/* The pair key, as the zbm_encoder_bmprot CBMC target checks it. */
/*@ requires pbc<=2; assigns \nothing; ensures \result==4*bitmap+pbc; */
int proof_bmprot_of(uint8_t bitmap, int pbc);
/*@ requires \valid_read(p+(0 .. 4)); assigns \nothing; */
static uint32_t zbm_row_key(const uint8_t *p);
/* A bucket's first entry, as the zbm_encoder_row_geom CBMC target checks it. */
/*@ requires row_geom(ways,sh); assigns \nothing; ensures \result+ways<=262144; */
size_t proof_bucket_base(uint32_t key, int sh, unsigned ways);
/* A ring lane and the reach test, as the zbm_encoder_bmprot CBMC target checks them. */
/*@ requires 0<=i<8; assigns \nothing; ensures \result<=0xffff; */
uint32_t proof_ring_lane(uint64_t ring, int i);
/*@ requires band<=65527; assigns \nothing; ensures \result==(d<8 || d>band+8); */
int proof_out_of_band(uint32_t d, uint32_t band);
/*@ requires \valid(lo) && \valid(hi) && \separated(lo,hi); assigns *lo,*hi; */
static void zbm_mru8_touch(uint64_t *lo, uint64_t *hi, uint32_t p);
/*@ requires \valid_read(s);
   requires \valid_read(s->dp_ncand + (0 .. ZBM_MAX_BITMAP_COUNT - 1));
   requires 1 <= s->dp_cand_stride <= 255;
   requires \valid_read(s->dp_cand + (0 .. ZBM_MAX_BITMAP_COUNT * s->dp_cand_stride - 1));
   requires \forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> s->dp_ncand[b] <= s->dp_cand_stride;
   requires \forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * s->dp_cand_stride <= k < b * s->dp_cand_stride + s->dp_ncand[b] ==>
     8 <= s->dp_cand[k] <= s->preread + 8 * b;
   assigns \nothing;
   ensures cands_ok(s);
*/
static void proof_cands_ok(const struct zbm_compress_state *s) { }
'''

# zbm_commit_block_pbc and zbm_commit_block as frama/commit_block.py proves them.
COMMIT=r'''
/*@ requires \valid(state) && \valid(run_bmprot) && \valid(run_len);
 requires \separated(state,run_bmprot,run_len);
 requires 0<=state->bmp_cnt<ZBM_MAX_BITMAP_COUNT;
 requires period>=8;
 requires 0<=period_bytecnt<=2;
 requires 0<=*run_len<=state->bmp_cnt;
 requires \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 requires \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt;
 requires live_counts(&state->usecnts[0]);
 assigns state->bitmaps[state->bmp_cnt],state->periods[state->bmp_cnt],state->bmp_cnt,state->period,state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],*run_bmprot,*run_len;
 ensures state->bmp_cnt==\old(state->bmp_cnt)+1;
 ensures state->period==period;
 ensures 1<=*run_len<=state->bmp_cnt;
 ensures \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 ensures \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt;
 ensures live_counts(&state->usecnts[0]);
*/
static void zbm_commit_block_pbc(struct zbm_compress_state *state, uint8_t bitmap, uint16_t period,
                                 int period_bytecnt, int *run_bmprot, int *run_len);
/*@ requires \valid(state) && \valid(run_bmprot) && \valid(run_len);
 requires \separated(state,run_bmprot,run_len);
 requires 0<=state->bmp_cnt<ZBM_MAX_BITMAP_COUNT;
 requires period>=8;
 requires 0<=*run_len<=state->bmp_cnt;
 requires \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 requires \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt;
 requires live_counts(&state->usecnts[0]);
 assigns state->bitmaps[state->bmp_cnt],state->periods[state->bmp_cnt],state->bmp_cnt,state->period,state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],*run_bmprot,*run_len;
 ensures state->bmp_cnt==\old(state->bmp_cnt)+1;
 ensures state->period==period;
 ensures 1<=*run_len<=state->bmp_cnt;
 ensures \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 ensures \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt;
 ensures live_counts(&state->usecnts[0]);
*/
static void zbm_commit_block(struct zbm_compress_state *state, uint8_t bitmap, uint16_t period,
                             int *run_bmprot, int *run_len);
'''

# zbm_row_index_range's CBMC contract (ZBM_ROW_TABLES_OK) in ACSL.
INDEX=r'''
/*@ requires \valid(state);
 requires row_geom(state->row_ways,state->row_sh);
 requires \valid(TAB);
 requires state->row_tab2==\null || (18<=state->row_sh2<=31 && \valid(TAB2) && \separated(TAB2,state));
 requires state->buf_len<=0x1000000000000 && \object_pointer(state->buf_base) && \valid_read(BUF);
 assigns state->row_tab[0 .. 262143],state->row_tab2[0 .. 65535];
*/
static void zbm_row_index_range(struct zbm_compress_state *state, uint32_t from, uint32_t to);
'''.replace('TAB2',TAB2).replace('TAB',TAB).replace('BUF',BUF)

NEEDLE_SHORT=r'''
/*@ requires 0<=bytecnt<=7 && \valid_read(src+(0 .. bytecnt-1)); assigns \nothing; */
'''
NEEDLE=r'''
/*@ requires \valid_read(state);
 requires state->read<state->decmp_len;
 requires \valid_read(state->src+(0 .. (state->decmp_len-state->read<8 ? state->decmp_len-state->read : 8)-1));
 assigns \nothing;
 ensures \result.bytecnt==(state->decmp_len-state->read<8 ? state->decmp_len-state->read : 8);
*/
'''

CANDS_OK=r'''(\forall integer i; 0<=i<n ==> 8<=cands[i].period<=@POS)'''.replace('@POS',POS)

SCORE_LOOP=r'''
/*@ requires \valid(state) && \valid_read(cands+(0 .. n-1)) && 1<=n<=2;
 requires \valid(out_bitmap) && \valid(out_pbc) && \separated(out_bitmap,out_pbc,state);
 requires bytecnt==(state->decmp_len-state->read<8 ? state->decmp_len-state->read : 8);
 requires whole==(bytecnt==8) && (look ==> whole && state->read+16<=state->decmp_len);
 requires 0<=run_len<ZBM_MAX_BITMAP_COUNT;
 GEOMETRY
 requires CANDS_OK;
 assigns *out_bitmap,*out_pbc;
 ensures 0<=\result<n && 0<=*out_pbc<=2;
*/
'''.replace('GEOMETRY',GEOMETRY.strip()).replace('CANDS_OK',CANDS_OK)

COMMIT_REQ=r'''
 requires \valid(run_bmprot) && \valid(run_len) && \separated(state,run_bmprot,run_len,BUF);
 requires 0<=state->bmp_cnt<ZBM_MAX_BITMAP_COUNT;
 requires 0<=*run_len<=state->bmp_cnt;
 requires \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 requires \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt;
 requires live_counts(&state->usecnts[0]);
'''.replace('BUF',BUF)
COMMIT_ENS=r'''
 ensures state->bmp_cnt==\old(state->bmp_cnt)+1;
 ensures 1<=*run_len<=state->bmp_cnt;
 ensures \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 ensures \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt;
 ensures live_counts(&state->usecnts[0]);
'''
SCORE_COMMIT=r'''
/*@ requires \valid(state) && \valid_read(cands+(0 .. n-1)) && 1<=n<=2;
 requires \separated(cands+(0 .. n-1),state,run_bmprot,run_len);
 requires bytecnt==(state->decmp_len-state->read<8 ? state->decmp_len-state->read : 8);
 GEOMETRY
 COMMIT_REQ
 requires CANDS_OK;
 assigns state->bitmaps[state->bmp_cnt],state->periods[state->bmp_cnt],state->bmp_cnt,state->period,state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],*run_bmprot,*run_len;
 COMMIT_ENS
 ensures \exists integer i; 0<=i<n && state->period==\old(cands[i].period);
*/
'''.replace('GEOMETRY',GEOMETRY.strip()).replace('COMMIT_REQ',COMMIT_REQ.strip()).replace('COMMIT_ENS',COMMIT_ENS.strip()).replace('CANDS_OK',CANDS_OK)

GENERIC=r'''
/*@ requires \valid(state);
 GEOMETRY
 TABLES_OK
 ROW_PARAMS
 COMMIT_REQ
 requires state->dp_recording ==> \separated(run_bmprot,run_len,CAND);
 requires state->row_tab2==\null || \separated(run_bmprot,run_len,TAB2);
 requires state->read<state->decmp_len && state->read%8==0 && state->bmp_cnt==state->read/8;
 requires @POS>=8 && @POS+8<=UINT32_MAX;
 requires KEPT;
 assigns state->bitmaps[state->bmp_cnt],state->periods[state->bmp_cnt],state->bmp_cnt,state->period,
  state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],*run_bmprot,*run_len,state->row_mru,state->row_mru2,
  state->row_tab[0 .. 262143],state->row_tab2[0 .. 65535],state->index_pos,state->src,state->read,
  state->dp_ncand[state->bmp_cnt .. (state->dp_recording ? state->bmp_cnt : state->bmp_cnt-1)],state->dp_cand[state->bmp_cnt*state->dp_cand_stride .. state->bmp_cnt*state->dp_cand_stride+(state->dp_recording ? state->dp_cand_stride-1 : -1)];
 ensures state->read==\old(state->read)+(\old(state->decmp_len-state->read)<8 ? \old(state->decmp_len-state->read) : 8);
 ensures state->src==state->buf_base+@POS;
 ensures state->dp_recording ==> state->dp_ncand[\old(state->bmp_cnt)]>=1;
 COMMIT_ENS
 ensures KEPT;
*/
'''.replace('GEOMETRY',GEOMETRY.strip()).replace('TABLES_OK',TABLES_OK.strip()).replace('ROW_PARAMS',ROW_PARAMS.strip()).replace('COMMIT_REQ',COMMIT_REQ.strip()) \
   .replace('COMMIT_ENS',COMMIT_ENS.strip()).replace('KEPT',KEPT.strip()).replace('CAND',CAND).replace('TAB2',TAB2).replace('@POS',POS)


def cut(source,start,end):
    a=source.index(start);b=source.index(end,a)
    return source[a:b]


# The replacements the generators perform on shipping text, recorded per
# generated function so that wp_common can check each generated body against
# the shipping text with exactly these edits (rewrite_check.Rewrite).
SUBS={}
SECTION=['']


def section(name):
    SECTION[0]=name
    SUBS[name]=[]


def sub(text,old,new,count=1):
    assert text.count(old)==count,old
    SUBS.setdefault(SECTION[0],[]).append((old,new))
    return text.replace(old,new)


def generate(source):
    g=source[:source.index(PREFIX_END)]+PREDICATES+row_defines(source)+HELPERS+COMMIT+INDEX
    # The giveup gate and lookahead constants the scorer uses.
    g+=cut(source,'#define ZBM_LOOKAHEAD_WEIGHT','static uint8_t zbm_diff_count_only(uint64_t xor);')
    g+=r'''/*@ requires 0<=len; assigns \nothing; ensures 0<=\result<=1; */
'''+cut(source,'static int zbm_nibble_extend_delta(int len)','/* zbm_bmprot() for a pair')
    g+=cut(source,'struct zbm_candidate {','/* A chunk\'s final block only')
    section('')
    short=cut(source,'static uint64_t zbm_load_needle_short(','/* The needle and this block')
    short=sub(short,'    for(i = 0; i < bytecnt; ++i)',
              '    /*@ loop invariant 0<=i<=bytecnt; loop assigns i,needle; loop variant bytecnt-i; */\n'
              '    for(i = 0; i < bytecnt; ++i)')
    g+=NEEDLE_SHORT+short
    g+=cut(source,'struct zbm_needle {','static struct zbm_needle zbm_read_needle(')
    g+=NEEDLE+cut(source,'static struct zbm_needle zbm_read_needle(','/*\n * Scores the gathered')
    section('zbm_score_loop')
    loop=cut(source,'static inline int zbm_score_loop(','static void zbm_score_and_commit_candidates(')
    loop=sub(loop,'int bmprot = zbm_bmprot_of(cand_bitmap, period_bytecnt);',
             'int bmprot = proof_bmprot_of(cand_bitmap, period_bytecnt);')
    loop=sub(loop,'    for(i = 0; i < n; ++i) {',
             '    /*@ loop invariant 0<=i<=n && 0<=best_idx<n && 0<=best_pbc<=2;\n'
             '     loop assigns i,best_idx,best_cost,best_pbc,best_pops,bitmap,gate_max;\n'
             '     loop variant n-i; */\n    for(i = 0; i < n; ++i) {')
    g+=SCORE_LOOP+loop
    commit=cut(source,'static void zbm_score_and_commit_candidates(','static void zbm_snapshot_save(')
    g+=SCORE_COMMIT+commit
    g+=r'''/*@ requires \valid_read(state) && 0<=state->params.p.row.dist_cache_size; assigns \nothing; ensures 0<=\result<=8; */
'''+cut(source,'static inline int zbm_row_mru_lanes(','/*\n * One block, the general form')
    section('zbm_decide_block_row_generic')
    gen=cut(source,'static void zbm_decide_block_row_generic(','/* The loop-invariant vectors')
    gen=sub(gen,'uint32_t cp = (uint32_t)((i < 4 ? state->row_mru : state->row_mru2) >> (16 * (i & 3))) & 0xffffu;',
            'uint32_t cp = proof_ring_lane(i < 4 ? state->row_mru : state->row_mru2, i);')
    gen=sub(gen,'(e & ~ZBM_ROW_POS_MASK) != epoch_hi || d - 8u > band','(e & ~ZBM_ROW_POS_MASK) != epoch_hi || proof_out_of_band(d, band)')
    gen=sub(gen,'uint32_t *b = tab + (size_t)zbm_row_bucket(zbm_row_key(base + here), sh) * ways;',
            'uint32_t *b = tab + proof_bucket_base(zbm_row_key(base + here), sh, ways);')
    gen=sub(gen,'        for(i = 1; i < nl; ++i) {',
            '        /*@ loop invariant 1<=i && (i<=nl || nl<1) && 8<=best_d<=@POS && best_d<=65535;\n'
            '         loop assigns i,best_cost,best_d;\n         loop variant nl-i; */\n'
            '        for(i = 1; i < nl; ++i) {'.replace('@POS',POS))
    gen=sub(gen,'        for(j = 0; j < nwin && pos >= 8; ++j) {',
            '        /*@ loop invariant 0<=j && (j<=nwin || nwin<=0) && 8<=best_d<=@POS && best_d<=65535;\n'
            '         loop assigns j,best_cost,best_d;\n         loop variant nwin-j; */\n'
            '        for(j = 0; j < nwin && pos >= 8; ++j) {'.replace('@POS',POS))
    gen=sub(gen,'            for(k = 0; k < ways; ++k) {',
            '            /*@ loop invariant 0<=k<=ways && 8<=best_d<=@POS && best_d<=65535;\n'
            '             loop assigns k,best_cost,best_d;\n             loop variant ways-k; */\n'
            '            for(k = 0; k < ways; ++k) {'.replace('@POS',POS))
    gen=sub(gen,'        for(q = 0; q < nrec; ++q)',
            '        /*@ assert 0<=blk<ZBM_MAX_BITMAP_COUNT && 1<=nrec<=2 && nrec<=state->dp_cand_stride; */\n'
            '        /*@ assert 0<=blk*state->dp_cand_stride && blk*state->dp_cand_stride+nrec-1<ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride; */\n'
            '        /*@ assert blk*state->dp_cand_stride+nrec<=blk*state->dp_cand_stride+state->dp_cand_stride; */\n'
            '        /*@ assert \\forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * state->dp_cand_stride <= k < b * state->dp_cand_stride + state->dp_ncand[b] ==> 8 <= state->dp_cand[k] <= state->preread + 8 * b; */\n'
            '        /*@ loop invariant 0<=q<=nrec;\n'
            '         loop invariant \\forall integer k; blk*state->dp_cand_stride<=k<blk*state->dp_cand_stride+q ==> 8<=state->dp_cand[k]<=@POS;\n'
            '         loop invariant \\forall integer b; 0<=b<ZBM_MAX_BITMAP_COUNT ==> state->dp_ncand[b]<=state->dp_cand_stride;\n'
            '         loop invariant \\forall integer k, b; 0<=b<ZBM_MAX_BITMAP_COUNT && b!=blk && b*state->dp_cand_stride<=k<b*state->dp_cand_stride+state->dp_ncand[b] ==>\n'
            '          8<=state->dp_cand[k]<=state->preread+8*b;\n'
            '         loop assigns q,state->dp_cand[blk*state->dp_cand_stride .. blk*state->dp_cand_stride+nrec-1];\n'
            '         loop variant nrec-q; */\n'
            '        for(q = 0; q < nrec; ++q)'.replace('@POS',POS))
    gen=sub(gen,'        state->dp_ncand[blk] = (uint8_t)nrec;\n',
            '        state->dp_ncand[blk] = (uint8_t)nrec;\n'
            '        /*@ assert \\forall integer b; 0<=b<ZBM_MAX_BITMAP_COUNT ==> state->dp_ncand[b]<=state->dp_cand_stride; */\n'
            '        /*@ assert \\forall integer k, b; 0<=b<ZBM_MAX_BITMAP_COUNT && b*state->dp_cand_stride<=k<b*state->dp_cand_stride+state->dp_ncand[b] ==> 8<=state->dp_cand[k]<=state->preread+8*b; */\n'
            '        proof_cands_ok(state);\n'
            '        /*@ assert cands_ok(state); */\n')
    g+=GENERIC+gen
    return g


def declared_rewrites():
    return {
        'zbm_score_loop':Rewrite('the candidate-pair key is computed by a contract (proof_bmprot_of, CBMC-checked); the rest are loop annotations',
                                 subs=list(SUBS['zbm_score_loop'])),
        'zbm_decide_block_row_generic':Rewrite('the ring lane extraction, the out-of-band test and the bucket base are computed by '
            'pure contracts (proof_ring_lane, proof_out_of_band, proof_bucket_base, checked by CBMC row targets); the rest are loop annotations',
            subs=list(SUBS['zbm_decide_block_row_generic']))}


MUTANTS=[
    # a candidate distance outside [8, position] reaches the DP table and the history loads
    ('row_generic_no_band_check','proof_out_of_band(d, band)','0'),
    # one bucket entry past the bucket
    ('row_generic_bucket_overread','for(k = 0; k < ways; ++k) {','for(k = 0; k <= ways; ++k) {'),
    # a ring lane past the eight the ring holds
    ('row_generic_ring_overread','for(i = 1; i < nl; ++i) {','for(i = 1; i <= nl; ++i) {'),
]

FUNCTIONS=['proof_cands_ok','zbm_nibble_extend_delta','zbm_load_needle_short','zbm_read_needle','zbm_score_loop',
           'zbm_score_and_commit_candidates','zbm_row_mru_lanes','zbm_decide_block_row_generic']


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-row-generic');output.mkdir(parents=True,exist_ok=True)
    verify('row_generic',generate(source),output,FUNCTIONS,1,split=True,allowed_warnings=POINTER_FRAMES,
           transformed=declared_rewrites(),harness_functions=('proof_cands_ok',))
    if args.mutants:
        # Unsafe variants of the generated text (the sites are inside the edited
        # functions, so they are mutated after generation).
        good=generate(source)
        for tag,old,new in MUTANTS:
            assert good.count(old)==1,'mutation site changed: '+old
            verify(tag,good.replace(old,new),output,['zbm_decide_block_row_generic'],1,False,split=True,
                   allowed_warnings=POINTER_FRAMES)


if __name__=='__main__':
    main()
