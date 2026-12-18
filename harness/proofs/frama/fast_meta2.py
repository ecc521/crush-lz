#!/usr/bin/env python3
"""Fast bitmap numbers and metadata area 2: zbm_fast_nums_meta2 on the
portable, NEON and SSE branches.

Every store stays inside bmap_nums and [d2, d2_end), the result is NULL or
inside that range, and on success every block's number is at most 14, which
zbm_write_metadata_3 requires. The native branches run over explicit
architecture contracts: footprints for loads and stores, exact lane values
for the dup, min and store of the numbers, and any value for the rest. The
key load's 16 bytes are the eight (bitmap, period_bytecnt) pairs it reads.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode=True
from wp_common import verify
from rewrite_check import Rewrite

PC8=r'''/*@ requires bm<=255; assigns \nothing; ensures 0<=\result<=8; */
static uint32_t proof_pc8(uint32_t bm);
'''

KEY=r'''/* Registered zbm_encoder_key exact arithmetic. */
/*@ requires \valid_read(bmap); requires bmap->period_bytecnt<=2;
 assigns \nothing;
 ensures \result==bmap->bitmap+256*bmap->period_bytecnt;
 ensures \result<768;
*/
unsigned proof_bmap_key(const struct zbm_bmap *bmap);
#define zbm_bmkey(p) proof_bmap_key(p)
static const uint8_t zbm_pack_row[256][16];
'''

NEON=r'''
/* The portable crush_simd.h types (lanes in .v); the intrinsics are renamed
 * P_ so the portable bodies stay out of the way. */
/*@ requires \valid_read(b+(0 .. 7)); assigns \nothing; */
uint16x8_t proof_ld_keys(const struct zbm_bmap *b);
/*@ requires \valid_read(p+(0 .. 15)); assigns \nothing; */
uint8x16_t P_vld1q_u8(const uint8_t *p);
/*@ requires \valid(p+(0 .. 7)); assigns p[0 .. 7];
 ensures \forall integer k; 0<=k<8 ==> p[k]==v.v[k]; */
void P_vst1_u8(uint8_t *p,uint8x8_t v);
/* The same store, for the numbers, with the bound it carries over. */
/*@ requires \valid(p+(i .. i+7)) && \forall integer k; 0<=k<8 ==> v.v[k]<=14;
 assigns p[i .. i+7];
 ensures \forall integer q; i<=q<i+8 ==> p[q]==v.v[q-i] && p[q]<=14; */
void P_vst1_nums(uint8_t *p,int i,uint8x8_t v);
/*@ assigns \nothing; ensures \forall integer k; 0<=k<8 ==> \result.v[k]==x; */
uint8x8_t P_vdup_n_u8(uint8_t x);
/*@ assigns \nothing;
 ensures \forall integer k; 0<=k<8 ==> \result.v[k]==(a.v[k]<b.v[k] ? a.v[k] : b.v[k]); */
uint8x8_t P_vmin_u8(uint8x8_t a,uint8x8_t b);
/*@ assigns \nothing; */ uint8_t P_vaddv_u8(uint8x8_t v);
/*@ assigns \nothing; */ uint16x8_t P_vdupq_n_u16(uint16_t x);
/*@ assigns \nothing; */ uint16x8_t P_vshrq_n_u16(uint16x8_t a,int n);
/*@ assigns \nothing; */ uint16x8_t P_vbslq_u16(uint16x8_t m,uint16x8_t a,uint16x8_t b);
/*@ assigns \nothing; */ uint16x8_t P_vceqq_u16(uint16x8_t a,uint16x8_t b);
/*@ assigns \nothing; */ uint8x8_t P_vmovn_u16(uint16x8_t a);
/*@ assigns \nothing; */ uint8x8_t P_vclt_u8(uint8x8_t a,uint8x8_t b);
/*@ assigns \nothing; */ uint8x8_t P_vand_u8(uint8x8_t a,uint8x8_t b);
/*@ assigns \nothing; */ uint8x8_t P_vtbl1_u8(uint8x8_t t,uint8x8_t i);
/*@ assigns \nothing; */ uint8x8_t P_vget_low_u8(uint8x16_t v);
/*@ assigns \nothing; */ uint8x8_t proof_bits(void);
/* A row of zbm_pack_row, in bounds for any mask up to 255. */
/*@ requires mask<=255; assigns \nothing; */ uint8x16_t proof_row_vec(uint32_t mask);
'''

SSE=r'''
typedef struct { uint8_t lane[16]; } __m128i;
/*@ requires \valid_read(b+(0 .. 7)); assigns \nothing; */
__m128i proof_ld_keys(const struct zbm_bmap *b);
/*@ requires \valid_read(p+(0 .. 7)); assigns \nothing; */
__m128i proof_loadl(const uint8_t *p);
/* A row of zbm_pack_row, in bounds for any mask up to 255. */
/*@ requires mask<=255; assigns \nothing; */ __m128i proof_row_vec(uint32_t mask);
/*@ requires \valid(p+(0 .. 7)); assigns p[0 .. 7];
 ensures \forall integer k; 0<=k<8 ==> p[k]==v.lane[k]; */
void proof_storel(uint8_t *p,__m128i v);
/* The same store, for the numbers, with the bound it carries over. */
/*@ requires \valid(p+(i .. i+7)) && \forall integer k; 0<=k<16 ==> v.lane[k]<=14;
 assigns p[i .. i+7];
 ensures \forall integer q; i<=q<i+8 ==> p[q]==v.lane[q-i] && p[q]<=14; */
void proof_store_nums(uint8_t *p,int i,__m128i v);
/*@ assigns \nothing; ensures \forall integer k; 0<=k<16 ==> \result.lane[k]==(uint8_t)x; */
__m128i _mm_set1_epi8(char x);
/*@ assigns \nothing;
 ensures \forall integer k; 0<=k<16 ==> \result.lane[k]==(a.lane[k]<b.lane[k] ? a.lane[k] : b.lane[k]); */
__m128i _mm_min_epu8(__m128i a,__m128i b);
/*@ assigns \nothing; */ __m128i _mm_set1_epi16(short x);
/*@ assigns \nothing; */ __m128i proof_srli8(__m128i a);
#define _mm_srli_epi16(a,n) proof_srli8(a)
/*@ assigns \nothing; */ __m128i _mm_blendv_epi8(__m128i a,__m128i b,__m128i m);
/*@ assigns \nothing; */ __m128i _mm_cmpeq_epi16(__m128i a,__m128i b);
/*@ assigns \nothing; */ __m128i _mm_packus_epi16(__m128i a,__m128i b);
/*@ assigns \nothing; */ int _mm_movemask_epi8(__m128i a);
/*@ assigns \nothing; */ __m128i _mm_cmplt_epi8(__m128i a,__m128i b);
/*@ assigns \nothing; */ __m128i _mm_and_si128(__m128i a,__m128i b);
/*@ assigns \nothing; */ __m128i _mm_shuffle_epi8(__m128i a,__m128i b);
'''

FIELDS=('&state->bmp_cnt,state->bitmaps+(0 .. ZBM_MAX_BITMAP_COUNT-1),state->top_bitmaps+(0 .. ZBM_BITMAP_COUNT-1),'
        'state->bmap_num_tbl+(0 .. ZBM_POSSIBLE_BMPROTS-1),state->bmap_nums+(0 .. ZBM_MAX_BITMAP_COUNT+15)')
D2='d2+(0 .. d2_end-d2-1)'
CONTRACT=r'''
/*@ requires \valid(state);
 requires 0<=state->bmp_cnt<=ZBM_MAX_BITMAP_COUNT;
 requires \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 requires \forall integer q; 0<=q<ZBM_BITMAP_COUNT ==> state->top_bitmaps[q].period_bytecnt<=2;
 requires \forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->bmap_num_tbl[q]<=14;
 requires \base_addr(d2)==\base_addr(d2_end) && 0<=d2_end-d2<=0x1000000000000;
 requires \valid(D2);
 requires \separated(FIELDS,D2);
 requires \separated(D2,&zbm_pack_row[0 .. 255][0 .. 15]);
 assigns state->bmap_nums[0 .. ZBM_MAX_BITMAP_COUNT+15],d2[0 .. d2_end-d2-1];
 assigns \result \from d2,d2_end,state,*state;
 ensures \result==\null || (\base_addr(\result)==\base_addr(d2) && d2<=\result<=d2_end);
 ensures \result!=\null ==> \forall integer q; 0<=q<state->bmp_cnt ==> state->bmap_nums[q]<=14;
*/
'''.replace('FIELDS',FIELDS).replace('D2',D2)


def function_text(source):
    a=source.index('static uint8_t *zbm_fast_nums_meta2(')
    b=source.index('/* Areas 1 and 2',a)
    return source[a:b]


def select_branch(body,variant):
    a=body.index('#if ZBM_FAST_NEON\n');s=body.index('#elif defined(__SSE4_1__)',a)
    e=body.index('#endif\n',s)
    neon=body[a+len('#if ZBM_FAST_NEON\n'):s]
    sse=body[body.index('\n',s)+1:e]
    chosen={'portable':'','neon':neon,'sse':sse}[variant]
    return body[:a]+chosen+body[e+len('#endif\n'):]


def annotate(body,variant):
    sub=[('    int i = 0, t;','    int i = 0, t;\n    uint8_t *const d2_0 = d2;')]
    if variant=='neon':
        sub+=[('vld1q_u16((const uint16_t *)(const void *)(bmaps + i))','proof_ld_keys(bmaps + i)'),
              ('ZBM_V8U8(1, 2, 4, 8, 16, 32, 64, (char)128)','proof_bits()'),
              ('vld1q_u8(zbm_pack_row[mask])','proof_row_vec(mask)')]
    if variant=='sse':
        sub+=[('_mm_loadu_si128((const __m128i *)(const void *)(bmaps + i))','proof_ld_keys(bmaps + i)'),
              ('_mm_storel_epi64((__m128i *)(void *)(nums + i), n8)','proof_storel(nums + i, n8)'),
              ('_mm_storel_epi64((__m128i *)(void *)d2,','proof_storel(d2,'),
              ('_mm_loadl_epi64((const __m128i *)(const void *)zbm_pack_row[mask])','proof_row_vec(mask)')]
    if variant!='portable':
        sub+=[('zbm_popcount8_table[mask]','proof_pc8(mask)')]
        vec='        for(; i + 8 <= cnt; i += 8) {'
        sub+=[(vec,r'''        /*@ loop invariant 0<=i<=cnt && i%8==0;
         loop invariant \base_addr(d2)==\base_addr(d2_0) && d2_0<=d2<=d2_end;
         loop invariant \forall integer q; 0<=q<i ==> nums[q]<=14;
         loop assigns i,t,d2,state->bmap_nums[0 .. ZBM_MAX_BITMAP_COUNT+15],d2_0[0 .. d2_end-d2_0-1];
         loop variant cnt-i;
         */
'''+vec),
              ('            for(t = ZBM_BITMAP_COUNT - 1; t >= 0; --t)\n',
               '''            /*@ loop invariant -1<=t<=ZBM_BITMAP_COUNT-1; loop assigns t,n; loop variant t+1; */
            for(t = ZBM_BITMAP_COUNT - 1; t >= 0; --t)\n'''),
              ('        for(t = 0; t < ZBM_BITMAP_COUNT; ++t)\n            top[t]',
               '''        /*@ loop invariant 0<=t<=ZBM_BITMAP_COUNT; loop assigns t,top[0 .. ZBM_BITMAP_COUNT-1]; loop variant ZBM_BITMAP_COUNT-t; */
        for(t = 0; t < ZBM_BITMAP_COUNT; ++t)\n            top[t]''')]
    tail='    for(; i < cnt; ++i) {'
    sub+=[(tail,r'''    /*@ loop invariant 0<=i<=cnt;
     loop invariant \base_addr(d2)==\base_addr(d2_0) && d2_0<=d2<=d2_end;
     loop invariant \forall integer q; 0<=q<i ==> nums[q]<=14;
     loop assigns i,d2,state->bmap_nums[0 .. ZBM_MAX_BITMAP_COUNT+15],d2_0[0 .. d2_end-d2_0-1];
     loop variant cnt-i;
     */
'''+tail)]
    for old,new in sub:
        assert body.count(old)>=1,(variant,old)
        body=body.replace(old,new)
    clamp={'neon':'n8 = vmin_u8(vmovn_u16(n), vdup_n_u8(ZBM_BITMAP_BASE + ZBM_BITMAP_COUNT - 1));',
           'sse':'n8 = _mm_min_epu8(_mm_packus_epi16(n, n), _mm_set1_epi8(ZBM_BITMAP_BASE + ZBM_BITMAP_COUNT - 1));'}.get(variant)
    if clamp and clamp in body:
        lanes={'neon':8,'sse':16}[variant];field={'neon':'v','sse':'lane'}[variant]
        assert body.count(clamp)==1
        body=body.replace(clamp,clamp+f'\n            /*@ assert \\forall integer k; 0<=k<{lanes} ==> n8.{field}[k]<=14; */')
    store={'neon':('vst1_u8(nums + i, n8);','vst1_nums(nums, i, n8);'),
           'sse':('proof_storel(nums + i, n8);','proof_store_nums(nums, i, n8);')}.get(variant)
    if store:
        assert body.count(store[0])==1
        body=body.replace(store[0],store[1]+'\n            /*@ assert \\forall integer q; i<=q<i+8 ==> nums[q]<=14; */')
    if variant=='neon':
        body=re.sub(r'\b(v[a-z0-9_]+)\(',r'P_\1(',body)
    return body


def generate(source,variant,mutant=None):
    if mutant:
        # Each mutant edits its variant's branch, the first match past its start.
        old,new=mutant
        start=source.index('zbm_fast_nums_meta2(')
        if variant=='sse':
            start=source.index('_mm_',start)
        i=source.index(old,start)
        source=source[:i]+new+source[i+len(old):]
    prefix=source[:source.index('static int zbm_bmprot(')]
    body=annotate(select_branch(function_text(source),variant),variant)
    return prefix+KEY+PC8+{'portable':'','neon':NEON,'sse':SSE}[variant]+CONTRACT+body


MUTANTS=[
    ('portable','scalar_unguarded','        if(d2_end - d2 < 1)\n            return NULL;\n',''),
    ('neon','neon_unguarded','            if(d2_end - d2 < 8)\n                return NULL;\n',''),
    ('neon','neon_unclamped','n8 = vmin_u8(vmovn_u16(n), vdup_n_u8(ZBM_BITMAP_BASE + ZBM_BITMAP_COUNT - 1));','n8 = vmovn_u16(n);'),
    ('sse','sse_short_guard','            if(d2_end - d2 < 8)','            if(d2_end - d2 < 7)'),
    ('sse','sse_unclamped','n8 = _mm_min_epu8(_mm_packus_epi16(n, n), _mm_set1_epi8(ZBM_BITMAP_BASE + ZBM_BITMAP_COUNT - 1));',
     'n8 = _mm_packus_epi16(n, n);'),
]

def rewrite_for(variant):
    subs=[('int i = 0, t;','int i = 0, t; uint8_t *const d2_0 = d2;')]
    if variant=='neon':
        subs+=[('vld1q_u16((const uint16_t *)(const void *)(bmaps + i))','proof_ld_keys(bmaps + i)'),
               ('ZBM_V8U8(1, 2, 4, 8, 16, 32, 64, (char)128)','proof_bits()'),
               ('vld1q_u8(zbm_pack_row[mask])','proof_row_vec(mask)')]
    if variant=='sse':
        subs+=[('_mm_loadu_si128((const __m128i *)(const void *)(bmaps + i))','proof_ld_keys(bmaps + i)'),
               ('_mm_storel_epi64((__m128i *)(void *)(nums + i), n8)','proof_storel(nums + i, n8)'),
               ('_mm_storel_epi64((__m128i *)(void *)d2,','proof_storel(d2,'),
               ('_mm_loadl_epi64((const __m128i *)(const void *)zbm_pack_row[mask])','proof_row_vec(mask)')]
    if variant!='portable':
        subs+=[('zbm_popcount8_table[mask]','proof_pc8(mask)')]
    if variant=='neon':
        subs+=[('vst1_u8(nums + i, n8);','vst1_nums(nums, i, n8);'),(r'\b(v[a-z0-9_]+)\(',r'P_\1(','re')]
    if variant=='sse':
        subs+=[('proof_storel(nums + i, n8);','proof_store_nums(nums, i, n8);')]
    return Rewrite(
        f'{variant} branch chosen by the preprocessor, as the build selects it; its intrinsics are replaced by contracted '
        'functions (architecture contracts, listed in the script) and the unaligned vector loads/stores and table reads '
        'by footprint-exact models; a local d2_0 remembers the start of area 2 for annotations',
        pre=lambda body: select_branch(body,variant),subs=subs)


MINIMUM={'portable':47,'neon':220,'sse':220}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-fast-meta2');output.mkdir(parents=True,exist_ok=True)
    for variant in ('portable','neon','sse'):
        verify('fast_meta2_'+variant,generate(source,variant),output,['zbm_fast_nums_meta2'],MINIMUM[variant],split=True,
               transformed={'zbm_fast_nums_meta2':rewrite_for(variant)})
    if args.mutants:
        for variant,tag,old,new in MUTANTS:
            verify(tag,generate(source,variant,(old,new)),output,['zbm_fast_nums_meta2'],30,False,split=True)


if __name__=='__main__':
    main()
