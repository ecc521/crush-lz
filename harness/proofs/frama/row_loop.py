#!/usr/bin/env python3
"""Shipping row-tier block loop: zbm_row_loop_w at every (ways, lookahead,
recording) instantiation, its noinline wrappers and the zbm_row_loop
dispatcher.

Each instantiation is its own copy of the shipping body with ways, la and
rec bound to constants, which is what the always_inline wrapper compiles
to. The searched block is split into its own function over copies of the
loop's locals. Vector intrinsics are contracts over the portable lane
types: loads and stores state their footprint, vgetq_lane_u32 and the
vdupq_n_* splats their lanes, and every other one returns an unconstrained
vector. The bucket hashes, the probe waves and the ring's admissibility
mask are contracts checked by CBMC on every ISA (zbm_row_* targets). The
proof is run twice: without and with the AVX2 near-period scan
(ZBM_SCAN_AVX2), the only loop text that differs between the portable,
NEON and x86-64-v3 builds.

Every lane costing under 64 is admissible (lane_ok): the probe waves'
contracts carry that through the min, and the scan lane gets it from the
scan-offset guard. A winner costs under 40, so its distance is in reach
with no guard of its own, and every candidate the loop records for the DP
(cost under 64) lies in [8, block position] (cands_ok).
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode=True
from wp_common import POINTER_FRAMES, verify
from rewrite_check import Rewrite
from row_common import row_defines, PREFIX_END, BUF, TAB, TAB2, CAND, POS, PREDICATES, TABLES_OK, GEOMETRY, KEPT, ROW_PARAMS

LANES=172  # lanebuf: 8 * 16 + 8 * ZBM_ROW2_WAYS + 8 + 4

# Intrinsic contracts over the portable types (crush_simd.h's CRUSH_SIMD_PORTABLE
# structs). Names are prefixed P_ so the portable bodies stay out of the way.
INTRINSICS=r'''
/*@ requires \valid_read(p+(0 .. 15)); assigns \nothing; */ uint8x16_t P_vld1q_u8(const uint8_t *p);
/*@ requires \valid_read(p+(0 .. 3)); assigns \nothing; */ uint32x4_t P_vld1q_u32(const uint32_t *p);
/*@ requires \valid_read(p); assigns \nothing; */ uint32x4_t P_vld1q_lane_u32(const uint32_t *p, uint32x4_t v, int l);
/*@ requires \valid_read(p); assigns \nothing; */ uint64x2_t P_vld1_u64(const uint64_t *p);
/*@ requires \valid(p+(0 .. 3)); assigns p[0 .. 3]; ensures \forall integer i; 0<=i<4 ==> p[i]==v.v[i]; */
void P_vst1q_u32(uint32_t *p, uint32x4_t v);
/*@ requires 0<=l<4; assigns \nothing; ensures \result==v.v[l]; */ uint32_t P_vgetq_lane_u32(uint32x4_t v, int l);
/*@ assigns \nothing; ensures \forall integer i; 0<=i<4 ==> \result.v[i]==x; */ uint32x4_t P_vdupq_n_u32(uint32_t x);
/*@ assigns \nothing; ensures \forall integer i; 0<=i<4 ==> \result.v[i]==x; */ int32x4_t P_vdupq_n_s32(int32_t x);
/*@ assigns \nothing; */ uint8x16_t P_vdupq_n_u8(uint8_t x);
/*@ assigns \nothing; */ uint16x8_t P_vdupq_n_u16(uint16_t x);
/*@ assigns \nothing; */ uint64x2_t P_vdupq_n_u64(uint64_t x);
/*@ assigns \nothing; */ uint8x8_t P_vdup_n_u8(uint8_t x);
/*@ assigns \nothing; */ uint8x16_t P_vcombine_u8(uint8x8_t a, uint8x8_t b);
/*@ assigns \nothing; */ uint64x2_t P_vcombine_u64(uint64x2_t a, uint64x2_t b);
/*@ assigns \nothing; */ uint32x4_t P_vreinterpretq_u32_u64(uint64x2_t a);
/*@ assigns \nothing; */ uint8x16_t P_vreinterpretq_u8_u64(uint64x2_t a);
/*@ assigns \nothing; */ uint32x4_t P_vuzp1q_u32(uint32x4_t a, uint32x4_t b);
/*@ assigns \nothing; */ uint32x4_t P_vuzp2q_u32(uint32x4_t a, uint32x4_t b);
/*@ assigns \nothing; */ uint32x4_t P_vaddq_u32(uint32x4_t a, uint32x4_t b);
/*@ assigns \nothing; ensures \forall integer i; 0<=i<4 ==> \result.v[i]==(a.v[i]<=b.v[i] ? a.v[i] : b.v[i]); */
uint32x4_t P_vminq_u32(uint32x4_t a, uint32x4_t b);
/*@ assigns \nothing; ensures (\forall integer i; 0<=i<4 ==> \result<=a.v[i]) && (\exists integer i; 0<=i<4 && \result==a.v[i]); */
uint32_t P_vminvq_u32(uint32x4_t a);
/*@ assigns \nothing; */ uint32x4_t P_vmovl_u16(uint16x4_t a);
/*@ assigns \nothing; */ uint16x4_t P_vcreate_u16(uint64_t a);
/*@ assigns \nothing; */ uint8x16_t P_vsubq_u8(uint8x16_t a, uint8x16_t b);
/*@ assigns \nothing; */ uint8x16_t P_vaddq_u8(uint8x16_t a, uint8x16_t b);
/*@ assigns \nothing; */ uint8x16_t P_vceqq_u8(uint8x16_t a, uint8x16_t b);
/*@ assigns \nothing; */ uint8x16_t P_vdupq_laneq_u8(uint8x16_t a, int l);
/*@ assigns \nothing; */ uint8x16_t P_vminq_u8(uint8x16_t a, uint8x16_t b);
/*@ assigns \nothing; */ uint8x16_t P_vorrq_u8(uint8x16_t a, uint8x16_t b);
/*@ assigns \nothing; */ uint8x16_t P_vshlq_n_u8(uint8x16_t a, int n);
/*@ assigns \nothing; */ uint8_t P_vminvq_u8(uint8x16_t a);
/*@ assigns \nothing; */ uint16x8_t P_vmovl_u8(uint8x8_t a);
/*@ assigns \nothing; */ uint8x8_t P_vget_low_u8(uint8x16_t a);
/*@ assigns \nothing; */ uint8x8_t P_vget_high_u8(uint8x16_t a);
/*@ assigns \nothing; */ uint16x8_t P_vminq_u16(uint16x8_t a, uint16x8_t b);
/*@ assigns \nothing; */ uint16x8_t P_vorrq_u16(uint16x8_t a, uint16x8_t b);
/*@ assigns \nothing; */ uint16x8_t P_vshlq_n_u16(uint16x8_t a, int n);
/*@ assigns \nothing; */ uint16x8_t P_vsubq_u16(uint16x8_t a, uint16x8_t b);
/*@ assigns \nothing; */ uint16_t P_vminvq_u16(uint16x8_t a);
'''

# The x86-64-v3 near-period scan's AVX2 intrinsics.
AVX2=r'''
typedef struct { uint8_t b[32]; } __m256i;
typedef uint8x16_t __m128i;
/*@ requires \valid_read(g+(0 .. 38)); assigns \nothing; */ __m256i zbm_scan32(const uint8_t *g, uint64_t needle);
/*@ assigns \nothing; */ __m256i _mm256_setr_epi8(char,char,char,char,char,char,char,char,char,char,char,char,char,char,char,char,
    char,char,char,char,char,char,char,char,char,char,char,char,char,char,char,char);
/*@ assigns \nothing; */ __m256i _mm256_setr_epi16(short,short,short,short,short,short,short,short,
    short,short,short,short,short,short,short,short);
/*@ assigns \nothing; */ __m256i _mm256_min_epu8(__m256i a, __m256i b);
/*@ assigns \nothing; */ __m256i _mm256_min_epu16(__m256i a, __m256i b);
/*@ assigns \nothing; */ __m256i _mm256_set1_epi8(char x);
/*@ assigns \nothing; */ __m256i _mm256_set1_epi16(short x);
/*@ assigns \nothing; */ __m256i _mm256_or_si256(__m256i a, __m256i b);
/*@ assigns \nothing; */ __m256i _mm256_and_si256(__m256i a, __m256i b);
/*@ assigns \nothing; */ __m256i _mm256_slli_epi16(__m256i a, int n);
/*@ assigns \nothing; */ __m256i _mm256_sub_epi8(__m256i a, __m256i b);
/*@ assigns \nothing; */ __m256i _mm256_sub_epi16(__m256i a, __m256i b);
/*@ assigns \nothing; */ __m256i _mm256_cvtepu8_epi16(__m128i a);
/*@ assigns \nothing; */ __m128i _mm256_castsi256_si128(__m256i a);
/*@ assigns \nothing; */ __m128i _mm256_extracti128_si256(__m256i a, int i);
/*@ assigns \nothing; */ uint8x16_t _mm_min_epu8(__m128i a, __m128i b);
/*@ assigns \nothing; */ uint16x8_t proof_mm_min_epu16(__m128i a, __m128i b);
#define _mm_min_epu16(a,b) proof_mm_min_epu16(a,b)
'''

# The row helpers, as their CBMC targets enforce them.
HELPERS=r'''
/*@ requires \valid_read(p+(0 .. 7)); assigns \nothing; */
static uint64_t zbm_load_u64(const uint8_t *p);
/*@ assigns \nothing; ensures \result<=8; */
static uint8_t zbm_popcount8(uint8_t v);
/*@ assigns \nothing; */ static uint8x8_t zbm_diff_mask8(uint64_t x);
/*@ requires \valid_read(k); assigns \nothing; */ static uint8_t zbm_mask_bitmap(uint8x8_t m, const struct zbm_row_k *k);
/*@ assigns \nothing; */ static uint64_t zbm_mru4_touch(uint64_t m, uint32_t p);
/*@ requires \valid(lo) && \valid(hi) && \separated(lo,hi); assigns *lo,*hi; */
static void zbm_mru8_touch(uint64_t *lo, uint64_t *hi, uint32_t p);
/* zbm_encoder_row_geom (CBMC). */
/*@ requires ways==1 || ways==2 || ways==4 || ways==8 || ways==16; assigns \nothing; ensures \result<ways; */
static unsigned zbm_row_slot(uint32_t pos, unsigned ways);
/*@ requires \valid_read(state) && 0<=state->params.p.row.dist_cache_size<=8; assigns \nothing; ensures 0<=\result<=8; */
static int zbm_row_mru_lanes(const struct zbm_compress_state *state);
/* The pair key and the record test, as zbm_encoder_bmprot (CBMC) checks them. */
/*@ requires pbc<=2; assigns \nothing; ensures \result==4*bitmap+pbc; */
int proof_bmprot_of(uint8_t bitmap, int pbc);
/*@ assigns \nothing; ensures \result==x%65536; */
uint32_t proof_low16(uint32_t x);
/*@ assigns \nothing; ensures \result==x/16777216; */
uint32_t proof_cost(uint32_t x);

/* zbm_row_hash8 / zbm_row_hash8_2 (CBMC zbm_row_hash8*): every window's
 * bucket inside its table. */
/*@ requires \valid_read(src+(0 .. 15)) && \valid_read(k) && row_geom(ways,sh);
 requires \forall integer i; 0<=i<4 ==> k->nsh.v[i]==-sh;
 requires \valid(hA) && \valid(hB) && \separated(hA,hB,k,src+(0 .. 15));
 assigns *hA,*hB;
 ensures \forall integer i; 0<=i<4 ==> hA->v[i]*ways+ways<=262144 && hB->v[i]*ways+ways<=262144;
*/
void proof_row_hash8(const uint8_t *src, const struct zbm_row_k *k, uint32x4_t *hA, uint32x4_t *hB, int sh, unsigned ways);
/*@ requires \valid_read(src+(0 .. 15)) && \valid_read(k) && 18<=sh2<=31;
 requires \forall integer i; 0<=i<4 ==> nsh2.v[i]==-sh2;
 requires \valid(hA) && \valid(hB) && \separated(hA,hB,k,src+(0 .. 15));
 assigns *hA,*hB;
 ensures \forall integer i; 0<=i<4 ==> hA->v[i]*4+4<=65536 && hB->v[i]*4+4<=65536;
*/
void proof_row_hash8_2(const uint8_t *src, const struct zbm_row_k *k, int32x4_t nsh2, uint32x4_t *hA, uint32x4_t *hB, int sh2);

/* The ring's admissibility mask: lanes of @m that are 0 or all ones,
 * narrowed to the distances in reach (CBMC zbm_row_ring_ok). */
/*@ requires \forall integer i; 0<=i<4 ==> m.v[i]==0 || m.v[i]==0xffffffff;
 requires \forall integer i; 0<=i<4 ==> bandv.v[i]==bandv.v[0] && bandv.v[0]<=65527;
 assigns \nothing;
 ensures \forall integer i; 0<=i<4 ==> \result.v[i]==0 || (\result.v[i]==0xffffffff && 8<=d.v[i]<=bandv.v[0]+8);
*/
uint32x4_t proof_ring_ok(uint32x4_t m, uint32x4_t d, uint32x4_t bandv);

/* A lane costing under 64 is admissible: the veto sets cost bit 6 (with
 * lookahead) or 7 (without). */
/*@ predicate lane_ok(integer x, integer band) = x/16777216<64 ==> 8<=x%65536<=band+8;
    predicate lanes_ok(uint32x4_t v, integer band) = \forall integer i; 0<=i<4 ==> lane_ok(v.v[i],band);
*/
/* The probe waves (CBMC zbm_row_probe4, zbm_row_slot_wave, zbm_row_group4):
 * loads only in [src - (band + 8), src + 16), and lanes that keep lane_ok. */
/*@ predicate band_ok{L}(struct zbm_row_k *k, uint8_t *src) =
     (\forall integer i; 0<=i<4 ==> k->bandv.v[i]==k->bandv.v[0]) && k->bandv.v[0]<=65527 &&
     \valid_read(src-(k->bandv.v[0]+8)+(0 .. k->bandv.v[0]+23));
*/
/*@ requires \valid_read(k) && band_ok(k,src);
 requires \forall integer i; 0<=i<4 ==> ok.v[i]==0 || (ok.v[i]==0xffffffff && 8<=d.v[i]<=k->bandv.v[0]+8);
 assigns \nothing;
 ensures lanes_ok(\result,k->bandv.v[0]);
*/
static uint32x4_t zbm_row_probe4(const uint8_t *src, uint32x4_t d, uint32x4_t ok, const struct zbm_row_k *k, const int la);
/*@ requires \valid_read(k) && band_ok(k,src) && \valid(nlanes) && \separated(nlanes,k);
 requires lanes_ok(acc,k->bandv.v[0]);
 requires lanes!=\null ==> 0<=*nlanes && *nlanes+4<=LANES && \valid(lanes+(*nlanes .. *nlanes+3)) && \separated(lanes+(*nlanes .. *nlanes+3),nlanes,k);
 assigns *nlanes,lanes[*nlanes .. *nlanes+3];
 ensures *nlanes==\old(*nlanes)+(lanes!=\null ? 4 : 0);
 ensures lanes_ok(\result,k->bandv.v[0]);
 ensures lanes!=\null ==> \forall integer q; \old(*nlanes)<=q<*nlanes ==> lane_ok(lanes[q],k->bandv.v[0]);
*/
static uint32x4_t zbm_row_slot_wave(const uint8_t *src, uint32x4_t E, uint32x4_t here, const struct zbm_row_k *k,
                                    uint32x4_t acc, const int la, uint32_t *lanes, int *nlanes);
/*@ requires \valid_read(k) && band_ok(k,src) && \valid(nlanes) && \separated(nlanes,k);
 requires lanes_ok(acc,k->bandv.v[0]);
 requires \valid_read(b0+(off .. off+3)) && \valid_read(b1+(off .. off+3)) && \valid_read(b2+(off .. off+3)) && \valid_read(b3+(off .. off+3));
 requires lanes!=\null ==> 0<=*nlanes && *nlanes+16<=LANES && \valid(lanes+(*nlanes .. *nlanes+15)) && \separated(lanes+(*nlanes .. *nlanes+15),nlanes,k);
 assigns *nlanes,lanes[*nlanes .. *nlanes+15];
 ensures *nlanes==\old(*nlanes)+(lanes!=\null ? 16 : 0);
 ensures lanes_ok(\result,k->bandv.v[0]);
 ensures lanes!=\null ==> \forall integer q; \old(*nlanes)<=q<*nlanes ==> lane_ok(lanes[q],k->bandv.v[0]);
*/
static uint32x4_t zbm_row_group4(const uint8_t *src, const uint32_t *b0, const uint32_t *b1, const uint32_t *b2,
                                 const uint32_t *b3, unsigned off, uint32x4_t here, const struct zbm_row_k *k,
                                 uint32x4_t acc, const int la, uint32_t *lanes, int *nlanes);
'''.replace('LANES',str(LANES))

SEARCH_ARGS=('struct zbm_compress_state *state, const uint8_t *src, uint32_t pos, uint32_t read, uint32_t decmp_len, '
             'uint64_t needle, uint8_t b0, int c, uint32_t e, uint32_t per, struct zbm_row_k k, '
             'uint32_t *bk0, uint32_t *bk1, uint32_t *bk2, uint32_t *bk3, uint32_t *bk4, uint32_t *bk5, uint32_t *bk6, uint32_t *bk7, '
             'uint32_t *bq0, uint32_t *bq1, uint32_t *bq2, uint32_t *bq3, uint32_t *bq4, uint32_t *bq5, uint32_t *bq6, uint32_t *bq7, '
             'uint32_t *tab2, uint32_t *lanes, uint64_t mru, uint64_t mru2, uint64_t mru_use, uint64_t mru2_use, '
             'uint32x4_t mru_ok0, uint32x4_t mru_ok1, int nl, uint32_t nseg, int run_bmprot, int run_len, '
             'zbm_usecnt_t pending, zbm_usecnt_t *uc, int cnt, struct zbm_bmap *nb, uint16_t *pp')
SEARCH_CALL=('state, src, pos, read, decmp_len, needle, b0, c, e, per, k, bk0, bk1, bk2, bk3, bk4, bk5, bk6, bk7, '
             'bq0, bq1, bq2, bq3, bq4, bq5, bq6, bq7, tab2, lanes, mru, mru2, mru_use, mru2_use, mru_ok0, mru_ok1, '
             'nl, nseg, run_bmprot, run_len, pending, uc, cnt, nb, pp')
STRUCT=r'''
struct proof_rsrch { uint8_t bitmap, next_b; int bp, next_c, cnt; uint32_t per; uint64_t mru, mru2, mru_use, mru2_use; };
'''
WIN='(\\valid_read(bkI+(0 .. ways-1)))'
QWIN='(\\valid_read(bqI+(0 .. 3)))'
SEARCH_CONTRACT=r'''
/*@ requires \valid(state) && \valid_read(BUF) && \separated(state,BUF);
 requires \base_addr(src)==\base_addr(state->buf_base) && src==state->buf_base+pos;
 requires 8<=pos && pos+16<=state->buf_len && pos+16<=UINT32_MAX;
 requires read<=decmp_len && read+8<=decmp_len && state->preread+read==pos;
 requires 8<=per<=pos && per<=65535;
 requires -1<=c<=8;
 requires 0<=nl<=8 && nseg<=CRUSHLZBITMAP_MAX_ROW_SCAN/16;
 requires LA==0 ==> nl<=4 && nseg<=2;
 requires \forall integer i; 0<=i<4 ==> mru_ok0.v[i]==0 || mru_ok0.v[i]==0xffffffff;
 requires \forall integer i; 0<=i<4 ==> mru_ok1.v[i]==0 || mru_ok1.v[i]==0xffffffff;
 requires WINS;
 requires tab2!=\null ==> QWINS;
 requires REC ==> lanes!=\null && \valid(lanes+(0 .. LANES-1)) && \separated(lanes+(0 .. LANES-1),state,BUF);
 requires REC==0 ==> lanes==\null;
 requires REC ==> tab2!=\null;
 requires 0<=cnt<ZBM_MAX_BITMAP_COUNT && 8*cnt==read;
 requires nb==&state->bitmaps[0] && pp==&state->periods[0] && uc==&state->usecnts[0];
 requires REC ==> 1<=state->dp_cand_stride<=255 && \valid(CAND) && \separated(CAND,state,BUF,lanes+(0 .. LANES-1));
 assigns state->bitmaps[cnt],state->periods[cnt],state->dp_ncand[cnt .. (REC ? cnt : cnt-1)],state->dp_cand[cnt*state->dp_cand_stride .. cnt*state->dp_cand_stride+(REC ? state->dp_cand_stride-1 : -1)],
  lanes[0 .. LANES-1];
 ensures \result.cnt==cnt+1;
 ensures 8<=\result.per<=pos && \result.per<=65535;
 ensures 0<=\result.bp<ZBM_POSSIBLE_BMPROTS && \result.bp%4!=3;
 ensures state->bitmaps[cnt].period_bytecnt<=2;
 ensures -1<=\result.next_c<=8;
 ensures REC ==> 1<=state->dp_ncand[cnt]<=state->dp_cand_stride &&
   (\forall integer q; 0<=q<state->dp_ncand[cnt] ==> 8<=state->dp_cand[cnt*state->dp_cand_stride+q]<=pos);
*/
'''

# The loop's own contract; the wrappers and the dispatcher share it.
CONTRACT=r'''
/*@ requires \valid(state) && \valid(run_bmprot_io) && \valid(run_len_io);
 requires \separated(state,run_bmprot_io,run_len_io,BUF);
 GEOMETRY
 TABLES_OK
 ROW_PARAMS
 requires state->dp_recording ==> \separated(run_bmprot_io,run_len_io,CAND);
 requires state->row_tab2==\null || \separated(run_bmprot_io,run_len_io,TAB2);
 requires state->dp_recording ==> state->row_tab2!=\null;
 requires state->read%8==0 && state->bmp_cnt==state->read/8;
 requires -1<=state->row_next_diff<=8;
 requires *run_bmprot_io==-1 || (0<=*run_bmprot_io<ZBM_POSSIBLE_BMPROTS && *run_bmprot_io%4!=3);
 requires 0<=*run_len_io<=state->bmp_cnt;
 requires KEPT;
 assigns state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],state->bmp_cnt,state->period,
  state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],*run_bmprot_io,*run_len_io,state->row_mru,state->row_mru2,state->row_next_diff,
  state->row_tab[0 .. 262143],state->row_tab2[0 .. 65535],state->index_pos,state->src,state->read,
  state->dp_ncand[0 .. (state->dp_recording ? ZBM_MAX_BITMAP_COUNT-1 : -1)],state->dp_cand[0 .. (state->dp_recording ? ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1 : -1)];
 ensures \old(state->read)<=state->read<=state->decmp_len;
 ensures state->read%8==0 && state->bmp_cnt==state->read/8;
 ensures state->src==state->buf_base+@POS;
 ensures state->row_next_diff==-1;
 ensures state->dp_recording ==> recorded(state,\old(state->bmp_cnt),state->bmp_cnt);
 ensures *run_bmprot_io==-1 || (0<=*run_bmprot_io<ZBM_POSSIBLE_BMPROTS && *run_bmprot_io%4!=3);
 ensures 0<=*run_len_io<=state->bmp_cnt;
 ensures KEPT;
*/
'''.replace('GEOMETRY',GEOMETRY.strip()).replace('TABLES_OK',TABLES_OK.strip()).replace('ROW_PARAMS',ROW_PARAMS.strip()) \
   .replace('KEPT',KEPT.strip()).replace('CAND',CAND).replace('TAB2',TAB2).replace('BUF',BUF).replace('@POS',POS)

INSTANCES=[(w,la,0) for la in (0,1) for w in (1,2,4,8,16)]+[(w,1,1) for w in (1,2,4,8,16)]


def tag(w,la,rec):
    return f'rec_w{w}' if rec else f'w{w}_{la}'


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


def rename(text):
    SUBS.setdefault(SECTION[0],[]).append((r'\b(v[a-z0-9_]+)\(',r'P_\1(','re'))
    return re.sub(r'\b(v[a-z0-9_]+)\(',r'P_\1(',text)


EXTRA=r"""
/*@ logic integer run_slot(integer r) = r==-1 ? 1023 : r; */
/* As zbm_encoder_bmprot (CBMC) checks them. */
/*@ requires -1<=r<ZBM_POSSIBLE_BMPROTS; assigns \nothing; ensures \result==run_slot(r); */
int proof_run_slot(int r);
/*@ assigns \nothing; ensures \result<64; */
uint32_t proof_mask63(uint32_t x);
/* The scan lane, as the loop builds it (CBMC zbm_row_scan_lane). */
/*@ requires 8<=soff<=263 && 0<=sok<=1 && (veto==1073741824 || veto==2147483648);
 requires sok==1 ==> cost<64;
 assigns \nothing;
 ensures \result/16777216<64 ==> sok==1 && \result%65536==soff;
*/
uint32_t proof_scan_lane(uint32_t cost, uint8_t sbm, uint32_t soff, uint32_t sok, uint32_t veto);
/*@ requires \valid(p+(0 .. 63)); assigns p[0 .. 63]; ensures \forall integer i; 0<=i<64 ==> p[i]==255; */
void proof_fill64(uint8_t *p);
"""

ADM='(8<=lanes[X]%65536<=band+8)'


def adm(x):
    return ADM.replace('X',x)


def search_fn(inner,w,la,rec):
    t=tag(w,la,rec)
    section('search_'+t)
    # The scan offset, winner and lanes as proof functions WP can read.
    SUBS[SECTION[0]].append((r'vandq_u32\((mru_ok[01]),vcleq_u32\(vsubq_u32\((d2?),vdupq_n_u32\(8\)\),k\.bandv\)\)',
                             r'proof_ring_ok(\1,\2,k.bandv)','re'))
    inner=re.sub(r'vandq_u32\((mru_ok[01]),\s*vcleq_u32\(vsubq_u32\((d2?), vdupq_n_u32\(8\)\), k\.bandv\)\)',
                 r'proof_ring_ok(\1, \2, k.bandv)',inner)
    assert inner.count('proof_ring_ok(')==2
    inner=sub(inner,'sval = ((4u * slit + snx) << 24) | ((uint32_t)sbm << 16) | soff | (sok ? 0u : 1u << 30);',
              'sval = proof_scan_lane(4u * slit + snx, sbm, soff, sok, 1u << 30);')
    inner=sub(inner,'sval = (slit << 24) | ((uint32_t)sbm << 16) | soff | (sok ? 0u : 128u << 24);',
              'sval = proof_scan_lane(slit, sbm, soff, sok, 128u << 24);')
    inner=sub(inner,'wcost = minv >> 24;','wcost = proof_cost(minv);')
    inner=sub(inner,'                    uint32_t c = lanes[li] >> 24;','                    uint32_t c = proof_cost(lanes[li]);')
    inner=sub(inner,'uint16_t d = (uint16_t)(lanes[li] & 0xffffu);','uint16_t d = (uint16_t)proof_low16(lanes[li]);',2)
    inner=sub(inner,'bp0 = (int)b0 << 2;','bp0 = proof_bmprot_of(b0, 0);')
    inner=sub(inner,'bp1 = (int)b1 << 2 | pbc1;','bp1 = proof_bmprot_of(b1, pbc1);')
    inner=sub(inner,'wd = minv & 0xffffu;','wd = proof_low16(minv);')
    inner=sub(inner,'memset(head, 0xff, sizeof(head));','proof_fill64(head);')
    inner=sub(inner,'uint32_t h0 = ((uint16_t)per_in ^ ((uint16_t)per_in >> 6)) & 63;',
              'uint32_t h0 = proof_mask63((uint16_t)per_in ^ ((uint16_t)per_in >> 6));')
    inner=sub(inner,'uint32_t h = (d ^ (d >> 6)) & 63;','uint32_t h = proof_mask63(d ^ (d >> 6));')
    inner=sub(inner,'h = (h + 1) & 63;','h = proof_mask63(h + 1);')
    # Loop annotations.
    inner=sub(inner,'                for(g = 0; g < ways; g += 4) {',
              '                /*@ loop invariant 0<=g<=ways && g%4==0 && 0<=nlanes<=8+8*g && lanes_ok(acc,k.bandv.v[0]);\n'
              '                 loop invariant lanes!=\\null ==> \\forall integer q; 0<=q<nlanes ==> lane_ok(lanes[q],k.bandv.v[0]);\n'
              '                 loop invariant lanes==\\null ==> nlanes==0;\n'
              '                 loop assigns g,acc,nlanes,lanes[0 .. LANES-1];\n'
              '                 loop variant ways-g; */\n'
              '                for(g = 0; g < ways; g += 4) {')
    inner=sub(inner,'                    for(; sg < segs; ++sg) {',
              '                    /*@ loop invariant 0<=sg<=segs; loop assigns sg,smin; loop variant segs-sg; */\n'
              '                    for(; sg < segs; ++sg) {',2)
    inner=sub(inner,'                        for(; sg + 2 <= segs; sg += 2) {',
              '                        /*@ loop invariant 0<=sg<=segs; loop assigns sg,smin2; loop variant segs-sg; */\n'
              '                        for(; sg + 2 <= segs; sg += 2) {')
    inner=sub(inner,'                for(li = 0; li < nlanes; ++li) {',
              '                /*@ loop invariant 0<=li<=nlanes;\n'
              '                 loop invariant \\forall integer x; 0<=x<li ==> next[x]==255 || (next[x]<li && '+adm('next[x]')+');\n'
              '                 loop invariant \\forall integer x; 0<=x<64 ==> head[x]==255 || (head[x]<li && tail[x]<li && '+adm('head[x]')+');\n'
              '                 loop assigns li,head[0 .. 63],tail[0 .. 63],next[0 .. LANES-1];\n'
              '                 loop variant nlanes-li; */\n'
              '                for(li = 0; li < nlanes; ++li) {')
    outs='\\forall integer r; 0<=r<n ==> 8<=out[r]<=pos'
    chain=('li==255 || (0<=li<nlanes && '+adm('li')+')')
    inner=sub(inner,'                    for(ci = 0; ci < c_max && n < stride; ++ci) {',
              '                    /*@ loop invariant 0<=ci<=c_max<=64 && 1<=n<=stride;\n'
              f'                     loop invariant {outs};\n'
              '                     loop assigns ci,li,n,c_max,tab[0 .. 63],out[1 .. stride-1];\n'
              '                     loop variant 64-ci; */\n'
              '                    for(ci = 0; ci < c_max && n < stride; ++ci) {')
    inner=sub(inner,'                        for(li = head[ci]; li != 0xff && n < stride; li = next[li]) {\n'
                    '                            uint16_t d = (uint16_t)proof_low16(lanes[li]);\n'
                    '                            uint32_t h',
              f'                        /*@ loop invariant {chain};\n'
              f'                         loop invariant 1<=n<=stride && ci<c_max<=64 && {outs};\n'
              '                         loop assigns li,n,c_max,tab[0 .. 63],out[1 .. stride-1]; */\n'
              '                        for(li = head[ci]; li != 0xff && n < stride; li = next[li]) {\n'
              '                            uint16_t d = (uint16_t)proof_low16(lanes[li]);\n'
              '                            uint32_t h')
    inner=sub(inner,'                            while(tab[h] != 0) {',
              '                            /*@ loop invariant h<64; loop assigns h; */\n'
              '                            while(tab[h] != 0) {')
    inner=sub(inner,'                    for(ci = 0; ci < 64 && n < stride; ++ci) {',
              '                    /*@ loop invariant 0<=ci<=64 && 1<=n<=stride;\n'
              f'                     loop invariant {outs};\n'
              '                     loop assigns ci,li,n,out[1 .. stride-1];\n'
              '                     loop variant 64-ci; */\n'
              '                    for(ci = 0; ci < 64 && n < stride; ++ci) {')
    inner=sub(inner,'                        for(li = head[ci]; li != 0xff && n < stride; li = next[li]) {\n'
                    '                            uint16_t d = (uint16_t)proof_low16(lanes[li]);\n'
                    '                            int dup',
              f'                        /*@ loop invariant {chain};\n'
              f'                         loop invariant 1<=n<=stride && {outs};\n'
              '                         loop assigns li,n,out[1 .. stride-1]; */\n'
              '                        for(li = head[ci]; li != 0xff && n < stride; li = next[li]) {\n'
              '                            uint16_t d = (uint16_t)proof_low16(lanes[li]);\n'
              '                            int dup')
    inner=sub(inner,'                            for(q = 0; q < n; ++q)\n',
              '                            /*@ loop invariant 0<=q<=n; loop assigns q; loop variant n-q; */\n'
              '                            for(q = 0; q < n; ++q)\n')
    inner=inner.replace('LANES',str(LANES))
    wins=' && '.join(WIN.replace('I',str(i)).replace('ways',str(w)) for i in range(8))
    qwins=' && '.join(QWIN.replace('I',str(i)) for i in range(8))
    contract=(SEARCH_CONTRACT.replace('QWINS',qwins).replace('WINS',wins).replace('LANES',str(LANES))
              .replace('LA',str(la)).replace('REC',str(rec)).replace('BUF',BUF).replace('CAND',CAND))
    return (contract+f'static struct proof_rsrch proof_row_search_{t}({SEARCH_ARGS}, uint8_t next_b)\n{{\n'
            f'    const unsigned ways = {w};\n    const int la = {la}, rec = {rec};\n'
            '    int nlanes = 0;\n    uint8_t bitmap;\n    int bp, next_c = -1;\n    {\n'+rename(inner)+
            '    }\n    {\n        struct proof_rsrch r = { bitmap, next_b, bp, next_c, cnt, per, mru, mru2, mru_use, mru2_use };\n'
            '        return r;\n    }\n}\n\n')


def instance_contract(w,la,rec):
    extra=(f' requires state->row_ways=={w};\n'
           +(' requires state->dp_recording!=0;\n' if rec else ' requires state->dp_recording==0;\n')
           +('' if rec else f' requires state->params.p.row.lookahead=={la};\n'))
    return CONTRACT.replace('/*@ requires \\valid(state)','/*@\n'+extra+' requires \\valid(state)',1)


def loop_body(source,w,la,rec):
    t0=tag(w,la,rec)
    a=source.index('static __attribute__((always_inline)) inline\nvoid zbm_row_loop_w(')
    b=source.index('#define ZBM_ROW_LOOP(w, la)',a)
    body=source[a:b]
    sig=('void zbm_row_loop_w(struct zbm_compress_state *state, int *run_bmprot_io, int *run_len_io,\n'
         '                    const unsigned ways, const int la, const int rec)\n{\n')
    t=tag(w,la,rec)
    section('loop_'+t)
    body=sub(body,'static __attribute__((always_inline)) inline\n'+sig,
             f'static void proof_row_loop_{t}(struct zbm_compress_state *state, int *run_bmprot_io, int *run_len_io)\n{{\n'
             f'    const unsigned ways = {w};\n    const int la = {la}, rec = {rec};\n')
    head='        } else {\n            const int look_ok = read + 16 <= decmp_len;\n'
    tail='        }\n\n        /* The inserts, after every bucket has been read. */'
    i=body.index(head)+len('        } else {\n');j=body.index(tail,i)
    fn=search_fn(body[i:j],w,la,rec)
    SECTION[0]='loop_'+t
    call=(f'            struct proof_rsrch r = proof_row_search_{t}({SEARCH_CALL}, next_b);\n'
          '            bitmap = r.bitmap; next_b = r.next_b; bp = r.bp; next_c = r.next_c; cnt = r.cnt; per = r.per;\n'
          '            mru = r.mru; mru2 = r.mru2; mru_use = r.mru_use; mru2_use = r.mru2_use;\n')
    body=body[:i]+call+body[j:]
    body=sub(body,'zbm_row_hash8(src, &k, &hA, &hB);','proof_row_hash8(src, &k, &hA, &hB, state->row_sh, ways);')
    body=sub(body,'zbm_row_hash8_2(src, &k, nsh2, &gA, &gB);','proof_row_hash8_2(src, &k, nsh2, &gA, &gB, state->row_sh2);')
    body=sub(body,'run_bmprot & (ZBM_POSSIBLE_BMPROTS - 1)','proof_run_slot(run_bmprot)',2)
    body=sub(body,'            bp = (int)bitmap << 2;\n','            bp = proof_bmprot_of(bitmap, 0);\n')
    pre='    if(next_c < 0 && nblocks > 0) {'
    body=sub(body,pre,'    const uint32_t proof_nb0 = nblocks, proof_pos0 = pos;\n'+pre)
    main='    for(; nblocks > 0; --nblocks) {'
    inv=r"""    /*@ loop invariant nblocks<=proof_nb0;
     loop invariant pos==proof_pos0+8*(proof_nb0-nblocks) && read==state->read+8*(proof_nb0-nblocks);
     loop invariant src==state->buf_base+pos;
     loop invariant proof_nb0>0 ==> proof_pos0>=8 && proof_pos0+8*(proof_nb0-1)+16<=buf_len;
     loop invariant read+8*nblocks<=decmp_len;
     loop invariant cnt==state->bmp_cnt+(proof_nb0-nblocks) && 8*cnt==read;
     loop invariant 8<=per<=65535 && (pos>=8 ==> per<=pos);
     loop invariant -1<=next_c<=8;
     loop invariant run_bmprot==-1 ==> pending==0;
     loop invariant run_bmprot==-1 || (0<=run_bmprot<ZBM_POSSIBLE_BMPROTS && run_bmprot%4!=3);
     loop invariant 0<=pending<=cnt && 0<=run_len<=cnt;
     loop invariant \forall integer q; 0<=q<cnt ==> nb[q].period_bytecnt<=2;
     loop invariant \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> uc[q]+(q==run_slot(run_bmprot) ? pending : 0)<=cnt;
     loop invariant live_counts(uc);
     loop invariant state->dp_recording ==> cands_ok(state);
     loop invariant rec ==> recorded(state,state->bmp_cnt,cnt);
     loop assigns nblocks,src,read,pos,cnt,per,run_bmprot,run_len,pending,mru,mru2,mru_use,mru2_use,next_c,next_b,nlanes,
      lanebuf[0 .. LANES-1],state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],
      state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],state->row_tab[0 .. 262143],state->row_tab2[0 .. 65535],
      state->dp_ncand[0 .. (rec ? ZBM_MAX_BITMAP_COUNT-1 : -1)],state->dp_cand[0 .. (rec ? ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1 : -1)];
     loop variant nblocks;
     */
""".replace('LANES',str(LANES))
    body=sub(body,main,inv+main)
    return fn,rename(body)


def hot_defines(source):
    names=('ZBM_ROW_HOT_SHIFT','ZBM_ROW_HOT_COST','ZBM_ROW_LOOKAHEAD_WEIGHT','ZBM_ROW_LOOKAHEAD_CAP',
           'ZBM_GIVEUP_GATE','ZBM_GIVEUP_FLOOR','ZBM_GIVEUP_ON','ZBM_GIVEUP_VETO','ZBM_TAB_SLACK_BITS')
    lines=[l for l in source.splitlines() if any(l.startswith('#define '+n+' ') for n in names)]
    assert len(lines)==len(names),lines
    return '\n'.join(lines)+'\n'


def generate(source,avx2,mutant=None,instances=INSTANCES):
    if mutant:
        old,new=mutant
        i=source.index(old,source.index('void zbm_row_loop_w('))
        source=source[:i]+new+source[i+len(old):]
    # Same value: both operands are 0 or 1 and free of side effects.
    section('global')
    source=sub(source,'int ext = (rl < 3u) | ((rl >= 18u) & ((rl - 3u) % 15u == 0u));',
               'int ext = (rl < 3u) || ((rl >= 18u) && ((rl - 3u) % 15u == 0u));')
    source=sub(source,'take1 = (cost1 < cost0) | ((cost1 == cost0) & (pop1 < pop0));',
               'take1 = (cost1 < cost0) || ((cost1 == cost0) && (pop1 < pop0));')
    g=source[:source.index(PREFIX_END)]+PREDICATES+row_defines(source)+f'#define ZBM_SCAN_AVX2 {int(avx2)}\n'+hot_defines(source)
    g+=source[source.index('/* The loop-invariant vectors of the block loop. */'):source.index('/* Bucket indices of a block')]
    g+=INTRINSICS+(AVX2 if avx2 else '')+HELPERS+EXTRA+STRUCT
    for w,la,rec in instances:
        fn,body=loop_body(source,w,la,rec)
        g+=fn+instance_contract(w,la,rec)+body
    a=source.index('#define ZBM_ROW_LOOP(w, la)')
    b=source.index('static long zbm_decide_chunk_row(',a)
    tail=source[a:b]
    tail=sub(tail,'zbm_row_loop_w(state, run_bmprot, run_len, w, la, 0);','proof_row_loop_w##w##_##la(state, run_bmprot, run_len);')
    tail=sub(tail,'zbm_row_loop_w(state, run_bmprot, run_len, w, 1, 1);','proof_row_loop_rec_w##w(state, run_bmprot, run_len);')
    decl=''.join(instance_contract(w,la,rec)+f'static void zbm_row_loop_{tag(w,la,rec)}(struct zbm_compress_state *state, int *run_bmprot_io, int *run_len_io);\n'
                 for w,la,rec in INSTANCES)
    disp='static void zbm_row_loop(struct zbm_compress_state *state, int *run_bmprot, int *run_len)\n{'
    tail=sub(tail,disp,CONTRACT.replace('run_bmprot_io','run_bmprot').replace('run_len_io','run_len')+disp)
    return g+decl+tail


def functions(instances=INSTANCES,dispatcher=True):
    f=[]
    for w,la,rec in instances:
        t=tag(w,la,rec)
        f+=[f'proof_row_search_{t}',f'proof_row_loop_{t}',f'zbm_row_loop_{t}']
    return f+(['zbm_row_loop'] if dispatcher else [])


SEARCH_START='const int look_ok = read + 16 <= decmp_len;'
SEARCH_END='} { const unsigned slot = zbm_row_slot(pos, ways);'


def declared_rewrites(instances=INSTANCES,dispatcher=True):
    out={}
    glob=list(SUBS.get('global',[]))
    for w,la,rec in instances:
        t=tag(w,la,rec)
        out[f'proof_row_search_{t}']=Rewrite(
            f'the searched-block branch of zbm_row_loop_w (ways {w}, lookahead {la}, recording {rec}) as its own function over copies '
            'of the loop locals, returning the values it changes; vector intrinsics renamed to their portable-type contracts; the '
            'scan lane, winner cost and distance, the candidate-chain hash, the 0xff fill, the ring mask and the pair key are '
            'computed by pure contracts (checked by the CBMC zbm_row_* targets); loop annotations are comments',
            source='zbm_row_loop_w',piece=(SEARCH_START,SEARCH_END),
            before=f'{{ const unsigned ways = {w}; const int la = {la}, rec = {rec}; int nlanes = 0; uint8_t bitmap; int bp, next_c = -1; {{',
            after='} { struct proof_rsrch r = { bitmap, next_b, bp, next_c, cnt, per, mru, mru2, mru_use, mru2_use }; return r; } }',
            subs=glob+list(SUBS[f'search_{t}']),optional=True)
        call=(f'struct proof_rsrch r = proof_row_search_{t}({SEARCH_CALL}, next_b); '
              'bitmap = r.bitmap; next_b = r.next_b; bp = r.bp; next_c = r.next_c; cnt = r.cnt; per = r.per; '
              'mru = r.mru; mru2 = r.mru2; mru_use = r.mru_use; mru2_use = r.mru2_use; ')
        out[f'proof_row_loop_{t}']=Rewrite(
            f'zbm_row_loop_w with ways, lookahead and recording bound to ({w}, {la}, {rec}) (the always_inline wrapper compiles to '
            'this) and the searched branch called through proof_row_search; the bucket hashes, run-slot mask and pair key are '
            'pure contracts (CBMC zbm_row_* / zbm_encoder_bmprot); vector intrinsics renamed to their portable-type contracts',
            source='zbm_row_loop_w',piece=(None,None),before=f'{{ const unsigned ways = {w}; const int la = {la}, rec = {rec};',after='}',
            subs=glob+[('cut',SEARCH_START,SEARCH_END,call)]+list(SUBS[f'loop_{t}']),optional=True)
        if rec:
            out[f'zbm_row_loop_{t}']=Rewrite(f'noinline wrapper macro (ways {w}, recording), calling the proof instance',
                macro=('ZBM_ROW_LOOP_REC',str(w)),
                subs=[('zbm_row_loop_w(state, run_bmprot, run_len, w, 1, 1);','proof_row_loop_rec_w##w(state, run_bmprot, run_len);')])
        else:
            out[f'zbm_row_loop_{t}']=Rewrite(f'noinline wrapper macro (ways {w}, lookahead {la}), calling the proof instance',
                macro=('ZBM_ROW_LOOP',f'{w}, {la}'),
                subs=[('zbm_row_loop_w(state, run_bmprot, run_len, w, la, 0);','proof_row_loop_w##w##_##la(state, run_bmprot, run_len);')])
    return out


MUTANTS=[
    ('row_no_scan_guard','sok &= soff <= pos;','(void)0;'),
    ('row_winner_past_veto','found = la ? (int)wcost < 4 * c + 8 : (int)wcost < c;',
     'found = la ? (int)wcost < 4 * c + 64 : (int)wcost < c;'),
    ('row_record_past_veto','if(c < 64u) {','if(c < 65u) {'),
]
MINIMUM={0:1,1:1}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--avx2',type=int,choices=(0,1),action='append')
    parser.add_argument('--instance',action='append',help='debug: prove only w,la,rec')
    parser.add_argument('--emit',action='store_true',help='write the generated files and stop')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-row-loop');output.mkdir(parents=True,exist_ok=True)
    inst=INSTANCES
    if args.instance:
        inst=[tuple(int(x) for x in i.split(',')) for i in args.instance]
    for avx2 in args.avx2 or (0,1):
        g=generate(source,avx2,instances=inst)
        name=f'row_loop_avx2_{avx2}'
        if args.emit:
            (output/(name+'.c')).write_text(g)
            continue
        verify(name,g,output,functions(inst,not args.instance),MINIMUM[avx2] if not args.instance else 1,split=True,
               allowed_warnings=POINTER_FRAMES,transformed=declared_rewrites(inst))
    if args.mutants:
        for tag,old,new in MUTANTS:
            verify(tag,generate(source,0,(old,new),instances=[(16,1,1)]),output,functions([(16,1,1)],False),100,False,
                   split=True,allowed_warnings=POINTER_FRAMES)


if __name__=='__main__':
    main()
