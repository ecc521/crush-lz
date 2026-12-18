#!/usr/bin/env python3
"""Shipping fast block loop: zbm_fast_loop_w at every window count, its four
noinline wrappers and the zbm_fast_loop dispatcher.

Each window count is proved as its own copy of the shipping body with W bound
to that constant, which is what the always_inline wrapper compiles to. The
loop is proved once per probe/pack branch: portable (with the portable probe
and pack bodies), NEON and SSE (with their probe and pack bodies over
footprint contracts for each intrinsic; vaddv_u8 returns uint8_t). The
candidate scorer, the bucket hash and the skip step are replaced by the
contracts their CBMC targets enforce (zbm_fast_score, zbm_fast_hash8,
zbm_fast_skip and their _neon/_sse variants). memcpy of the (bitmap,
period_bytecnt) pair is a contract storing both fields in little-endian
order; zbm_popcount8_table lookups are a function proved here to return the
table entry, every entry at most 8.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode=True
from wp_common import POINTER_FRAMES, verify, function_body
from rewrite_check import Rewrite


LIT='(*litp)+(0 .. state->decmp_len-state->read+7)'
M1='(*m1p)+(0 .. 2*((state->decmp_len-state->read)/8)+1)'
BUF='state->buf_base+(0 .. state->buf_len-1)'
FIELDS=('&state->src,&state->read,&state->bmp_cnt,&state->period,&state->preread,'
        '&state->decmp_len,&state->buf_base,&state->buf_len,&state->row_sh,&state->row_epoch,'
        '&state->params,state->bitmaps+(0 .. ZBM_MAX_BITMAP_COUNT-1),state->key_usecnts+(0 .. (3<<8)-1),'
        'state->row_tab+(0 .. 65535)')

CONTRACT=r'''
/*@ requires \valid(state) && \valid(litp) && \valid(m1p);
 requires 16<=state->row_sh<=31;
 requires 0<=state->params.p.fast.skip_shift<=11;
 requires state->read<=state->decmp_len<=CRUSHLZBITMAP_CHUNK_SIZE;
 requires state->read%8==0 && state->bmp_cnt==state->read/8;
 requires 8<=state->period;
 requires state->preread+state->read>=8 ==> state->period<=state->preread+state->read;
 requires state->preread+state->decmp_len<=UINT32_MAX;
 requires \base_addr(state->src)==\base_addr(state->buf_base);
 requires state->src-state->buf_base==state->preread+state->read;
 requires 1<=state->buf_len && state->preread+state->decmp_len<=state->buf_len<=0x1000000000000;
 requires \valid_read(BUF);
 requires \valid(LIT);
 requires \valid(M1);
 requires \separated(litp,m1p,state,BUF);
 requires \separated(litp,m1p,LIT,M1,BUF);
 requires \separated(LIT,M1,FIELDS);
 requires \separated(LIT,M1,&zbm_pack_row[0 .. 255][0 .. 15],zbm_popcount8_table+(0 .. 255));
 requires \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 requires \forall integer q; 0<=q<(3<<8) ==> state->key_usecnts[q]<=state->bmp_cnt;
 assigns state->src,state->read,state->bmp_cnt,state->period,*litp,*m1p,
  state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->key_usecnts[0 .. (3<<8)-1],state->row_tab[0 .. 65535],
  (*litp)[0 .. state->decmp_len-state->read+7],(*m1p)[0 .. 2*((state->decmp_len-state->read)/8)+1];
 ensures \old(state->read)<=state->read<=state->decmp_len;
 ensures state->read%8==0 && state->bmp_cnt==state->read/8;
 ensures state->src==state->buf_base+state->preread+state->read;
 ensures 8<=state->period;
 ensures state->preread+state->read>=8 ==> state->period<=state->preread+state->read;
 ensures \base_addr(*litp)==\base_addr(\old(*litp)) && 0<=*litp-\old(*litp)<=state->read-\old(state->read);
 ensures \base_addr(*m1p)==\base_addr(\old(*m1p)) && 0<=*m1p-\old(*m1p)<=2*((state->read-\old(state->read))/8);
 ensures \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 ensures \forall integer q; 0<=q<(3<<8) ==> state->key_usecnts[q]<=state->bmp_cnt;
*/
'''.replace('LIT',LIT).replace('M1',M1).replace('BUF',BUF).replace('FIELDS',FIELDS)

PC8=r'''/*@ requires bm<=255; assigns \nothing; ensures \result==zbm_popcount8_table[bm]; ensures 0<=\result<=8; */'''

HELPERS=r'''
#define ZBM_STAT(i) ((void)0)
/* zbm_pack8 on row bm of zbm_pack_row: the eight-byte footprint the
 * registered zbm_pack8 CBMC target enforces. */
/*@ requires bm<=255 && \valid(d+(0 .. 7)) && \valid_read(src+(0 .. 7));
 requires \separated(d+(0 .. 7),src+(0 .. 7));
 assigns d[0 .. 7];
*/
void proof_pack_row(uint8_t *d,const uint8_t *src,uint32_t bm);
/*@ requires \valid_read(p+(0 .. 7)); assigns \nothing; */
static uint64_t zbm_load_u64(const uint8_t *p);
/*@ assigns \nothing; */
static uint8_t zbm_diff_bitmap(uint64_t x);
TABLE
PC8
static uint32_t proof_pc8(uint32_t bm);
static const uint8_t zbm_pack_row[256][16];
/* The struct's byte order on a little-endian host. */
/*@ requires n==2 && \valid(kp) && \valid_read(s) && \separated(kp,s);
 assigns *kp;
 ensures kp->bitmap==*s%256 && kp->period_bytecnt==*s/256;
*/
void proof_store_pair(struct zbm_bmap *kp,const uint16_t *s,size_t n);
/* Enforced by the zbm_fast_score CBMC targets (ZBM_FAST_DDS_OK, ZBM_FAST_PICKED). */
/*@ requires K==4 || K==6 || K==10;
 requires \valid_read(src+(0 .. 7)) && \valid_read(dd+(0 .. 4*((K+3)/4)-1));
 requires \forall integer i; 0<=i<4*((K+3)/4) ==> 8<=dd[i]<=0xffff && \valid_read(src-dd[i]+(0 .. 7));
 assigns \nothing;
 ensures \result%65536==best%65536 || \exists integer i; 0<=i<4*((K+3)/4) && \result%65536==dd[i];
*/
static uint32_t zbm_fast_score(const uint8_t *src,uint64_t needle,const uint32_t *dd,const int K,uint32_t best);
/* Enforced by the zbm_fast_hash8 CBMC targets (ZBM_FAST_BUCKETS_OK). */
/*@ requires \valid_read(src+(0 .. 15)) && 16<=sh<=31;
 requires \valid(h+(0 .. 7)) && \separated(h+(0 .. 7),src+(0 .. 15));
 assigns h[0 .. 7];
 ensures \forall integer i; 0<=i<8 ==> h[i]<(1<<(32-sh));
 ensures \forall integer i; 0<=i<8 ==> h[i]<65536;
*/
static void zbm_fast_hash8(const uint8_t *src,int sh,uint32_t h[8]);
/* Enforced by the zbm_fast_skip CBMC target. */
/*@ requires failures<=ZBM_MAX_BITMAP_COUNT && 1<=shift<=31;
 assigns \nothing;
 ensures 8<=\result<=8+4*ZBM_MAX_BITMAP_COUNT;
*/
static size_t zbm_fast_skip_bytes(uint32_t failures,int shift);
/* The pair key, as the zbm_encoder_bmprot CBMC target checks it. */
/*@ requires bm<=255 && pbc<=2; assigns \nothing; ensures \result==bm+256*pbc; */
uint32_t proof_pair_key(uint32_t bm,uint32_t pbc);
/* The candidate clamp, as the zbm_encoder_bmprot CBMC target checks it. */
/*@ requires band<=65527; assigns \nothing; ensures \result==(8<=d<=band+8 ? d : 8); */
uint32_t proof_clamp(uint32_t d,uint32_t band);
/* The score seed and its distance field, as the zbm_encoder_bmprot CBMC target checks them. */
/*@ requires c<=8; assigns \nothing; ensures \result%65536==0; */
uint32_t proof_seed(uint32_t c);
/*@ assigns \nothing; ensures \result==x%65536; */
uint32_t proof_low16(uint32_t x);
struct proof_srch { uint32_t bm, pbc, mru0, mru1, per, fails; size_t skip_off; };
struct proof_step { uint32_t per, mru0, mru1, fails; size_t skip_off; uint32_t m1adv, dadv; };
'''

PROBE=r'''/*@ requires per<=0xffff && \valid(blk);
 requires \valid_read(src+(0 .. 7)) && \valid_read(src-per+(0 .. 7));
 requires \separated(blk,src+(0 .. 7),src-per+(0 .. 7));
 assigns *blk;
 ensures \result<=255;
 BLKENS
*/
'''
PACK=r'''/*@ requires bm<=255 && \valid(d+(0 .. 7));
 BLKREQ
 requires \separated(d+(0 .. 7),&zbm_pack_row[0 .. 255][0 .. 15]);
 assigns d[0 .. 7];
*/
'''

# Footprint contracts of the intrinsics the NEON and SSE probe and pack call.
NEON=r'''
/* The portable crush_simd.h vector types; the intrinsics are renamed P_ so
 * its portable bodies stay out of the way. */
/*@ requires \valid_read(p+(0 .. 7)); assigns \nothing; */
uint8x8_t P_vld1_u8(const uint8_t *p);
/*@ requires \valid(p+(0 .. 7)); assigns p[0 .. 7]; */
void P_vst1_u8(uint8_t *p,uint8x8_t v);
/*@ assigns \nothing; */ uint8x8_t P_vceq_u8(uint8x8_t a,uint8x8_t b);
/*@ assigns \nothing; */ uint8x8_t P_vbic_u8(uint8x8_t a,uint8x8_t b);
/*@ assigns \nothing; */ uint8_t P_vaddv_u8(uint8x8_t v);
/*@ assigns \nothing; */ uint8x8_t P_vtbl1_u8(uint8x8_t t,uint8x8_t i);
/*@ assigns \nothing; */ uint8x8_t P_vget_low_u8(uint8x16_t v);
/* The lane-bit constant, and a row of zbm_pack_row (in bounds for bm <= 255). */
/*@ assigns \nothing; */ uint8x8_t proof_bits(void);
/*@ requires bm<=255; assigns \nothing; */ uint8x16_t proof_row_vec(uint32_t bm);
'''
SSE=r'''
typedef struct { uint8_t lane[16]; } __m128i;
/*@ requires \valid_read((const uint8_t *)p+(0 .. 7)); assigns \nothing; */
__m128i proof_loadl(const uint8_t *p);
#define _mm_loadl_epi64(p) proof_loadl((const uint8_t *)(p))
/*@ requires \valid((uint8_t *)p+(0 .. 7)); assigns ((uint8_t *)p)[0 .. 7]; */
void proof_storel(uint8_t *p,__m128i v);
#define _mm_storel_epi64(p,v) proof_storel((uint8_t *)(p),v)
/*@ assigns \nothing; */
__m128i _mm_cmpeq_epi8(__m128i a,__m128i b);
/*@ assigns \nothing; */
int _mm_movemask_epi8(__m128i a);
/*@ assigns \nothing; */
__m128i _mm_shuffle_epi8(__m128i a,__m128i b);
/*@ requires bm<=255; assigns \nothing; */
__m128i proof_row_vec(uint32_t bm);
'''


# Declared rewrites (checked by wp_common against the shipping text).
# Replacements of the loop's pure helpers and the pair store by contracts
# the CBMC targets enforce (see the script's HELPERS).
LOOP_SUBS=[('memcpy(kp, &pair, sizeof(pair));','proof_store_pair(kp, &pair, sizeof(pair));'),
           ('(uint32_t)zbm_popcount8_table[bm] << 20','proof_seed(proof_pc8(bm))'),
           ('(best & 0xffffu) ? best & 0xffffu : per','proof_low16(best) ? proof_low16(best) : per'),
           ('zbm_popcount8_table[bm]','proof_pc8(bm)')]
CLAMPS=[('dist - 8u <= band ? dist : 8u','proof_clamp(dist, band)'),
        ('mru0 - 8u <= band ? mru0 : 8u','proof_clamp(mru0, band)'),
        ('mru1 - 8u <= band ? mru1 : 8u','proof_clamp(mru1, band)')]
SEARCH_START='const uint64_t needle = zbm_load_u64(src);'
SEARCH_END='} { const uint32_t key = bm | pbc << 8;'
STEP_START='zbm_fast_blk blk;'
STEP_END='} read += (uint32_t)(src - src0);'


def rewrites(variant,windows=(1,2,4,8)):
    out={}
    for w in windows:
        search_call=(f'struct proof_srch r = proof_search_w{w}({SEARCH_CALL}); bm = r.bm; pbc = r.pbc; m1 += r.pbc; '
                     'mru0 = r.mru0; mru1 = r.mru1; per = r.per; fails = r.fails; skip_off = r.skip_off; ')
        step_call=(f'struct proof_step r = proof_step_w{w}({STEP_CALL}); per = r.per; mru0 = r.mru0; mru1 = r.mru1; '
                   'fails = r.fails; skip_off = r.skip_off; m1 += r.m1adv; d += r.dadv; ')
        src='zbm_fast_loop_w'
        out[f'proof_search_w{w}']=Rewrite(
            f'the searched-block branch of zbm_fast_loop_w (window count {w}) as its own function over copies of the '
            'loop locals, returning the values it changes; the W dispatch selects that arm and the three candidate '
            'clamps, the score seed, the distance field and the popcount table are replaced by pure contracts enforced '
            'by CBMC targets',
            source=src,piece=(SEARCH_START,SEARCH_END),
            before=f'{{ const int W = {w}; uint32_t pbc = 0; {{',
            after='} { struct proof_srch r = { bm, pbc, mru0, mru1, per, fails, skip_off }; return r; } }',
            subs=[(
                'if(W == 1) { dd[3] = 8u; best = zbm_fast_score(src, needle, dd, 4, best); } '
                'else if(W == 2) { best = zbm_fast_score(src, needle, dd, 4, best); } '
                'else { dd[W + 2] = dd[W]; dd[W + 3] = dd[W + 1]; best = zbm_fast_score(src, needle, dd, W + 2, best); }',
                {1:'dd[3] = 8u; best = zbm_fast_score(src, needle, dd, 4, best);',
                 2:'best = zbm_fast_score(src, needle, dd, 4, best);'}.get(w,
                 'dd[W + 2] = dd[W]; dd[W + 3] = dd[W + 1]; best = zbm_fast_score(src, needle, dd, W + 2, best);'),
            )]+LOOP_SUBS+CLAMPS,optional=True)
        out[f'proof_step_w{w}']=Rewrite(
            f'the per-block step of zbm_fast_loop_w (window count {w}) as its own function over copies of the loop '
            'locals, with the search branch called through proof_search_w; the pair store, key and popcount are '
            'replaced by contracts enforced by CBMC targets',
            source=src,piece=(STEP_START,STEP_END),
            before='{ uint8_t *const d0 = d, *const m10 = m1; {',
            after='} { struct proof_step r = { per, mru0, mru1, fails, skip_off, (uint32_t)(m1 - m10), (uint32_t)(d - d0) }; return r; } }',
            subs=[('cut',SEARCH_START,SEARCH_END,search_call)]+LOOP_SUBS+
                 [('const uint32_t key = bm | pbc << 8;','const uint32_t key = proof_pair_key(bm, pbc);')],optional=True)
        out[f'proof_fast_loop_w{w}']=Rewrite(
            f'zbm_fast_loop_w with W bound to {w} (the always_inline wrapper compiles to this) and the per-block step '
            'called through proof_step_w',
            source=src,piece=(None,None),before=f'{{ const int W = {w};',after='}',
            subs=[('cut',STEP_START,STEP_END,step_call)])
        out[f'zbm_fast_loop_w{w}']=Rewrite(
            f'the noinline wrapper macro for window count {w}, calling the proof instance of zbm_fast_loop_w',
            macro=('ZBM_FAST_LOOP',str(w)),
            subs=[('zbm_fast_loop_w(state, litp, m1p, w);','proof_fast_loop_w##w(state, litp, m1p);')])
    return out


def branch_select(variant,name):
    def select(text):
        a=text.find('#if ZBM_FAST_NEON\ntypedef uint8x8_t zbm_fast_blk;')
        if a<0:
            return None
        region=text[a:text.index('#endif',a)]
        neon_start=region.index('typedef uint8x8_t zbm_fast_blk;')
        sse_start=region.index('#elif defined(__SSE4_1__)')
        port_start=region.index('#else\n')
        part={'neon':region[neon_start:sse_start],'sse':region[region.index('\n',sse_start)+1:port_start],
              'portable':region[port_start+len('#else\n'):]}[variant]
        return function_body(part,name)
    return select


def native_rewrites(variant):
    rename=[(r'\b(v[a-z0-9_]+)\(',r'P_\1(','re')] if variant=='neon' else []
    probe={'neon':[('vld1_u8(bits)','proof_bits()')],'sse':[],'portable':[]}[variant]
    pack={'neon':[('vld1q_u8(zbm_pack_row[bm])','proof_row_vec(bm)')],
          'sse':[('_mm_loadl_epi64((const __m128i *)(const void *)zbm_pack_row[bm])','proof_row_vec(bm)')],
          'portable':[('zbm_pack8(d, blk, zbm_pack_row[bm]);','proof_pack_row(d, blk, bm);')]}[variant]
    return {'zbm_fast_probe':Rewrite(f'the {variant} probe; NEON intrinsics are renamed to their portable-type contracts',
                                    select=branch_select(variant,'zbm_fast_probe'),subs=probe+rename),
            'zbm_fast_pack':Rewrite(f'the {variant} pack; the row load and 8-byte store are replaced by footprint-exact contracts',
                                   select=branch_select(variant,'zbm_fast_pack'),subs=pack+rename)}


def branch_text(source,variant):
    a=source.index('#if ZBM_FAST_NEON\ntypedef uint8x8_t zbm_fast_blk;')
    b=source.index('#endif',a)
    region=source[a:b]
    neon_start=region.index('typedef uint8x8_t zbm_fast_blk;')
    sse_start=region.index('#elif defined(__SSE4_1__)')
    port_start=region.index('#else\n')
    text={'neon':region[neon_start:sse_start],
          'sse':region[region.index('\n',sse_start)+1:port_start],
          'portable':region[port_start+len('#else\n'):]}[variant]
    if variant=='portable':
        blkens='ensures *blk==src;'
        blkreq=r'requires \valid_read(blk+(0 .. 7)) && \separated(d+(0 .. 7),blk+(0 .. 7));'
    else:
        blkens='';blkreq=''
    probe=PROBE.replace('BLKENS',blkens)
    pack=PACK.replace('BLKREQ',blkreq)
    sub={'neon':[('vld1_u8(bits)','proof_bits()'),('vld1q_u8(zbm_pack_row[bm])','proof_row_vec(bm)')],
         'sse':[('_mm_loadl_epi64((const __m128i *)(const void *)zbm_pack_row[bm])','proof_row_vec(bm)')],
         'portable':[('zbm_pack8(d, blk, zbm_pack_row[bm]);','proof_pack_row(d, blk, bm);')]}[variant]
    for old,new in sub:
        assert text.count(old)==1,old
        text=text.replace(old,new)
    if variant=='neon':
        text=re.sub(r'\b(v[a-z0-9_]+)\(',r'P_\1(',text)
    marker='static __attribute__((always_inline)) inline\n'
    assert text.count(marker)==2,variant
    first=text.index(marker);second=text.index(marker,first+1)
    text=text[:first]+probe+text[first:second]+pack+text[second:]
    # WP has no inline asm or vector extensions; the casts through void * are
    # kept by the SSE load/store macros above.
    return {'neon':NEON,'sse':SSE,'portable':''}[variant]+text


HERE='(pos0+(src-src0))'
SEARCH_CONTRACT=r"""
/*@ requires \base_addr(src)==\base_addr(src0) && src0<=src && 8<=HERE<=UINT32_MAX;
 requires \valid_read(src-HERE+(0 .. HERE+15));
 requires 16<=sh<=31 && 1<=skipsh<=31 && bm<=255;
 requires \valid(tab+(0 .. 65535)) && \valid(m1+(0 .. 1));
 requires 8<=per<=0xffff && per<=HERE;
 requires fails<ZBM_MAX_BITMAP_COUNT;
 requires \separated(tab+(0 .. 65535),m1+(0 .. 1),src-HERE+(0 .. HERE+15));
 requires \separated(m1+(0 .. 1),src-HERE+(0 .. HERE+15));
 assigns tab[0 .. 65535],m1[0 .. 1];
 ensures \result.bm<=255 && \result.pbc<=2;
 ensures 8<=\result.per<=0xffff && \result.per<=HERE;
 ensures \result.fails<=fails+1;
*/
""".replace('HERE',HERE)
SEARCH_ARGS=('const uint8_t *src, const uint8_t *src0, uint32_t pos0, uint32_t epoch_hi, int sh, uint32_t *tab, '
             'uint32_t keep0, uint32_t keep1, int skipsh, uint32_t bm, uint8_t *m1, uint32_t mru0, uint32_t mru1, '
             'uint32_t per, uint32_t fails, size_t skip_off')
SEARCH_CALL='src, src0, pos0, epoch_hi, sh, tab, keep0, keep1, skipsh, bm, m1, mru0, mru1, per, fails, skip_off'


def split_search(body,w):
    """The searched-block branch as its own function: the branch's text
    unchanged over copies of the loop's locals, its outputs returned in a
    struct the loop copies back."""
    head='        if(proof_pc8(bm) > acc && (size_t)(src - src0) >= skip_off) {\n'
    tail='        }\n\n        {\n            /* the (bitmap'
    assert body.count(head)==1 and body.count(tail)==1
    a=body.index(head)+len(head);b=body.index(tail)
    inner=body[a:b]
    bandl=next(l for l in inner.splitlines(True) if l.startswith('            const uint32_t band = '))
    assert inner.count(bandl)==1
    inner=inner.replace(bandl,bandl+'            /*@ assert here==pos0+(src-src0) && band+8<=here && band+8<=65535; */\n')
    for old,new in (('dist - 8u <= band ? dist : 8u','proof_clamp(dist, band)'),
                    ('mru0 - 8u <= band ? mru0 : 8u','proof_clamp(mru0, band)'),
                    ('mru1 - 8u <= band ? mru1 : 8u','proof_clamp(mru1, band)')):
        # A mutant may remove a clamp; the unmutated source has all three.
        assert inner.count(old)<=1,old
        inner=inner.replace(old,new)
    wbranch=(
        '            if(W == 1) {\n'
        '                dd[3] = 8u;\n'
        '                best = zbm_fast_score(src, needle, dd, 4, best);\n'
        '            } else if(W == 2) {\n'
        '                best = zbm_fast_score(src, needle, dd, 4, best);\n'
        '            } else {\n'
        '                dd[W + 2] = dd[W];\n'
        '                dd[W + 3] = dd[W + 1];\n'
        '                best = zbm_fast_score(src, needle, dd, W + 2, best);\n'
        '            }\n'
    )
    assert inner.count(wbranch)==1
    warm={
        1:'            dd[3] = 8u;\n            best = zbm_fast_score(src, needle, dd, 4, best);\n',
        2:'            best = zbm_fast_score(src, needle, dd, 4, best);\n',
    }.get(w,(
        '            dd[W + 2] = dd[W];\n'
        '            dd[W + 3] = dd[W + 1];\n'
        '            best = zbm_fast_score(src, needle, dd, W + 2, best);\n'
    ))
    inner=inner.replace(wbranch,warm)
    wloop='            for(j = 0; j < W; ++j) {'
    assert inner.count(wloop)==1
    inner=inner.replace(wloop,r"""            /*@ loop invariant 0<=j<=W;
             loop invariant \forall integer i; 0<=i<j ==> 8<=dd[i]<=0xffff && dd[i]<=here;
             loop assigns j,dd[0 .. 11];
             loop variant W-j;
             */
"""+wloop)
    iloop='            for(j = 0; j < 8; ++j)\n                tab[h[j]]'
    assert inner.count(iloop)==1
    inner=inner.replace(iloop,r"""            /*@ loop invariant 0<=j<=8;
             loop assigns j,tab[0 .. 65535];
             loop variant 8-j;
             */
"""+iloop)
    fn=(SEARCH_CONTRACT+f'static struct proof_srch proof_search_w{w}({SEARCH_ARGS})\n{{\n'
        f'    const int W = {w};\n    uint32_t pbc = 0;\n    {{\n'+inner+
        '    }\n    {\n        struct proof_srch r = { bm, pbc, mru0, mru1, per, fails, skip_off };\n'
        '        return r;\n    }\n}\n\n')
    call=(f'            struct proof_srch r = proof_search_w{w}({SEARCH_CALL});\n'
          '            bm = r.bm; pbc = r.pbc; m1 += r.pbc; mru0 = r.mru0; mru1 = r.mru1;\n'
          '            per = r.per; fails = r.fails; skip_off = r.skip_off;\n')
    body=body[:a]+call+body[b:]
    i=body.index('/*@')  # the loop's CONTRACT starts the function text
    return body[:i]+fn+body[i:]



STEP_ARGS=('const uint8_t *src, const uint8_t *src0, uint32_t pos0, uint32_t epoch_hi, int sh, uint32_t *tab, '
           'uint32_t keep0, uint32_t keep1, int skipsh, uint32_t acc, struct zbm_bmap *kp, zbm_usecnt_t *uc, '
           'uint8_t *d, uint8_t *m1, uint32_t mru0, uint32_t mru1, uint32_t per, uint32_t fails, size_t skip_off')
STEP_CALL='src, src0, pos0, epoch_hi, sh, tab, keep0, keep1, skipsh, acc, kp, uc, d, m1, mru0, mru1, per, fails, skip_off'
STEP_CONTRACT=r"""
/*@ requires \base_addr(src)==\base_addr(src0) && src0<=src && 8<=HERE<=UINT32_MAX;
 requires \valid_read(src-HERE+(0 .. HERE+15));
 requires 16<=sh<=31 && 1<=skipsh<=31;
 requires \valid(tab+(0 .. 65535)) && \valid(m1+(0 .. 1)) && \valid(d+(0 .. 7));
 requires \valid(kp) && \valid(uc+(0 .. (3<<8)-1));
 requires 8<=per<=0xffff && per<=HERE;
 requires fails<ZBM_MAX_BITMAP_COUNT;
 requires \separated(tab+(0 .. 65535),m1+(0 .. 1),d+(0 .. 7),kp,uc+(0 .. (3<<8)-1),src-HERE+(0 .. HERE+15));
 requires \separated(m1+(0 .. 1),d+(0 .. 7),kp,uc+(0 .. (3<<8)-1),src-HERE+(0 .. HERE+15));
 requires \separated(d+(0 .. 7),kp,uc+(0 .. (3<<8)-1),src-HERE+(0 .. HERE+15));
 requires \separated(kp,uc+(0 .. (3<<8)-1));
 requires \separated(d+(0 .. 7),&zbm_pack_row[0 .. 255][0 .. 15]);
 assigns tab[0 .. 65535],m1[0 .. 1],d[0 .. 7],*kp,uc[0 .. (3<<8)-1];
 ensures 8<=\result.per<=0xffff && \result.per<=HERE;
 ensures \result.fails<=fails+1;
 ensures \result.m1adv<=2 && \result.dadv<=8;
 ensures kp->period_bytecnt<=2;
 ensures \forall integer q; 0<=q<(3<<8) ==> uc[q]<=\old(uc[q])+1;
*/
""".replace('HERE',HERE)


def split_step(body,w):
    """The per-block step as its own function, like split_search."""
    head='    for(; src < end; src += 8, ++kp) {\n'
    tail='    }\n\n    read += (uint32_t)(src - src0);'
    assert body.count(head)==1 and body.count(tail)==1
    a=body.index(head)+len(head);b=body.index(tail)
    inner=body[a:b]
    keyl='            const uint32_t key = bm | pbc << 8;'
    assert inner.count(keyl)==1
    inner=inner.replace(keyl,'            const uint32_t key = proof_pair_key(bm, pbc);')
    fn=(STEP_CONTRACT+f'static struct proof_step proof_step_w{w}({STEP_ARGS})\n{{\n'
        '    uint8_t *const d0 = d, *const m10 = m1;\n    {\n'+inner+
        '    }\n    {\n        struct proof_step r = { per, mru0, mru1, fails, skip_off, (uint32_t)(m1 - m10), (uint32_t)(d - d0) };\n'
        '        return r;\n    }\n}\n\n')
    call=(f'        struct proof_step r = proof_step_w{w}({STEP_CALL});\n'
          '        per = r.per; mru0 = r.mru0; mru1 = r.mru1; fails = r.fails; skip_off = r.skip_off;\n'
          '        m1 += r.m1adv; d += r.dadv;\n')
    body=body[:a]+call+body[b:]
    i=body.index('/*@ requires \\valid(state) && \\valid(litp)')
    return body[:i]+fn+body[i:]


def loop_body(source,w):
    a=source.index('static __attribute__((always_inline)) inline\nvoid zbm_fast_loop_w(')
    b=source.index('#define ZBM_FAST_LOOP(w)',a)
    body=source[a:b]
    sig='void zbm_fast_loop_w(struct zbm_compress_state *state, uint8_t **litp, uint8_t **m1p, const int W)\n{\n'
    assert body.count(sig)==1
    body=body.replace('static __attribute__((always_inline)) inline\n'+sig,
                      CONTRACT+f'static void proof_fast_loop_w{w}(struct zbm_compress_state *state, uint8_t **litp, uint8_t **m1p)\n{{\n    const int W = {w};\n')
    for old,new in (('memcpy(kp, &pair, sizeof(pair));','proof_store_pair(kp, &pair, sizeof(pair));'),
                    ('(uint32_t)zbm_popcount8_table[bm] << 20','proof_seed(proof_pc8(bm))'),
                    ('(best & 0xffffu) ? best & 0xffffu : per','proof_low16(best) ? proof_low16(best) : per'),
                    ('zbm_popcount8_table[bm]','proof_pc8(bm)')):
        assert old in body,old
        body=body.replace(old,new)
    body=split_search(body,w)
    body=split_step(body,w)
    body=body.replace('    end = src + 8 * (size_t)nblocks;\n',
                      '    /*@ assert nblocks<=(decmp_len>=read+8 ? (decmp_len-read)/8 : 0); */\n'
                      '    /*@ assert 0<=8*nblocks<=decmp_len-read && 8*(size_t)nblocks==8*nblocks; */\n'
                      '    /*@ assert nblocks==0 || \\valid_read(state->buf_base+(pos0+8*(size_t)nblocks-1)); */\n'
                      '    end = src + 8 * (size_t)nblocks;\n')
    main='    for(; src < end; src += 8, ++kp) {'
    assert body.count(main)==1
    inv=r'''    /*@ loop invariant src0<=src<=end && (src-src0)%8==0;
     loop invariant src==state->buf_base+pos0+(src-src0);
     loop invariant end==src0+8*nblocks && 8*nblocks<=decmp_len-read;
     loop invariant nblocks>0 ==> pos0>=8 && pos0+8*nblocks+8<=buf_len;
     loop invariant kp==state->bitmaps+state->bmp_cnt+(src-src0)/8;
     loop invariant \base_addr(d)==\base_addr(*litp) && 0<=d-*litp<=src-src0;
     loop invariant \base_addr(m1)==\base_addr(*m1p) && 0<=m1-*m1p<=2*((src-src0)/8);
     loop invariant fails<=(src-src0)/8;
     loop invariant 8<=per<=0xffff;
     loop invariant pos0>=8 ==> per<=pos0+(src-src0);
     loop invariant \forall integer q; 0<=q<state->bmp_cnt+(src-src0)/8 ==> state->bitmaps[q].period_bytecnt<=2;
     loop invariant \forall integer q; 0<=q<(3<<8) ==> state->key_usecnts[q]<=state->bmp_cnt+(src-src0)/8;
     loop assigns src,kp,d,m1,mru0,mru1,per,fails,skip_off,
      state->bitmaps[state->bmp_cnt .. ZBM_MAX_BITMAP_COUNT-1],state->key_usecnts[0 .. (3<<8)-1],state->row_tab[0 .. 65535],
      (*litp)[0 .. state->decmp_len-state->read+7],(*m1p)[0 .. 2*((state->decmp_len-state->read)/8)+1];
     loop variant end-src;
     */
'''
    body=body.replace(main,inv+main)
    epi='    read += (uint32_t)(src - src0);\n'
    assert body.count(epi)==1
    body=body.replace(epi,r'''    /*@ assert src-src0==8*nblocks; */
    /*@ assert kp==state->bitmaps+state->bmp_cnt+nblocks; */
    /*@ assert src==state->buf_base+state->preread+state->read+8*nblocks; */
    /*@ assert read==state->read && read+8*nblocks<=state->decmp_len; */
    /*@ assert \base_addr(d)==\base_addr(*litp) && 0<=d-*litp<=8*nblocks; */
    /*@ assert \base_addr(m1)==\base_addr(*m1p) && 0<=m1-*m1p<=2*nblocks; */
'''+epi)
    fin='    *litp = d;\n    *m1p = m1;\n}'
    assert body.count(fin)==1
    body=body.replace(fin,'    *litp = d;\n    *m1p = m1;\n    /*@ assert m1p!=litp && *litp==d && *m1p==m1; */\n}')
    return body


def generate_pc8(source):
    """The popcount lookup on the table as the source defines it."""
    a=source.index('static const uint8_t zbm_popcount8_table[256] = {')
    table=source[a:source.index('};',a)+2]
    return ('#include <stdint.h>\n'+table+'\n'+PC8+
            '\nstatic uint32_t proof_pc8(uint32_t bm) { return zbm_popcount8_table[bm]; }\n')


def generate(source,variant,mutant=None,windows=(1,2,4,8)):
    if mutant:
        # Each mutant edits the loop body, the first match past its start.
        old,new=mutant
        i=source.index(old,source.index('void zbm_fast_loop_w('))
        source=source[:i]+new+source[i+len(old):]
    prefix=source[:source.index('static int zbm_bmprot(')]
    a=source.index('static const uint8_t zbm_popcount8_table[256] = {')
    g=prefix+HELPERS.replace('TABLE',source[a:source.index('};',a)+2]).replace('PC8',PC8)+branch_text(source,variant)
    for w in windows:
        g+=loop_body(source,w)
    a=source.index('#define ZBM_FAST_LOOP(w)')
    b=source.index('/*\n * A block the loop declines',a)
    tail=source[a:b]
    old='zbm_fast_loop_w(state, litp, m1p, w);'
    assert tail.count(old)==1
    tail=tail.replace(old,'proof_fast_loop_w##w(state, litp, m1p);')
    decl=''.join(CONTRACT+f'static void proof_fast_loop_w{w}(struct zbm_compress_state *state, uint8_t **litp, uint8_t **m1p);\n'
                 +CONTRACT+f'static void zbm_fast_loop_w{w}(struct zbm_compress_state *state, uint8_t **litp, uint8_t **m1p);\n'
                 for w in (1,2,4,8))
    disp='static void zbm_fast_loop(struct zbm_compress_state *state, uint8_t **litp, uint8_t **m1p)\n{'
    assert tail.count(disp)==1
    tail=tail.replace(disp,CONTRACT+disp)
    g+=decl+tail
    return g


FUNCTIONS=['zbm_fast_probe','zbm_fast_pack',
           'proof_search_w1','proof_search_w2','proof_search_w4','proof_search_w8',
           'proof_step_w1','proof_step_w2','proof_step_w4','proof_step_w8',
           'proof_fast_loop_w1','proof_fast_loop_w2','proof_fast_loop_w4','proof_fast_loop_w8',
           'zbm_fast_loop_w1','zbm_fast_loop_w2','zbm_fast_loop_w4','zbm_fast_loop_w8','zbm_fast_loop']

MUTANTS=[
    ('band_off_by_one','const uint32_t band = (here < ZBM_GREEDY_REACH ? here : ZBM_GREEDY_REACH) - 8u;',
     'const uint32_t band = (here < ZBM_GREEDY_REACH ? here : ZBM_GREEDY_REACH) - 7u;'),
    ('no_short_history_guard','        if(pos < 8)\n            nblk = 0;\n','\n'),
    ('buffer_tail_overread','uint32_t nbuf = buf_len >= (size_t)pos + 16 ? (uint32_t)((buf_len - pos - 16) / 8) + 1 : 0;',
     'uint32_t nbuf = buf_len >= (size_t)pos + 8 ? (uint32_t)((buf_len - pos - 8) / 8) + 1 : 0;'),
    ('mru_unclamped','dd[W] = mru0 - 8u <= band ? mru0 : 8u;','dd[W] = mru0;'),
]

MINIMUM={'portable':11678,'neon':11664,'sse':11658}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--variant',choices=('portable','neon','sse'),action='append')
    parser.add_argument('--windows',type=int,action='append',help='debug: prove only these window counts')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-fast-loop');output.mkdir(parents=True,exist_ok=True)
    verify('popcount_table',generate_pc8(source),output,['proof_pc8'],2,extra_args=('-wp-init-const',),harness_functions=('proof_pc8',))
    extra=()
    if args.windows:
        funcs=['zbm_fast_probe','zbm_fast_pack']+[f'{f}{w}' for w in args.windows for f in ('proof_search_w','proof_step_w','proof_fast_loop_w')]
        for variant in args.variant or ('portable',):
            verify('debug_'+variant,generate(source,variant,windows=args.windows),output,funcs,1,split=True,extra_args=extra,
                   allowed_warnings=POINTER_FRAMES,transformed={**rewrites(variant,args.windows),**native_rewrites(variant)})
        return
    for variant in args.variant or ('portable','neon','sse'):
        verify('fast_loop_'+variant,generate(source,variant),output,FUNCTIONS,MINIMUM[variant],split=True,extra_args=extra,
               allowed_warnings=POINTER_FRAMES,transformed={**rewrites(variant),**native_rewrites(variant)})
    if args.mutants:
        for tag,old,new in MUTANTS:
            verify(tag,generate(source,'portable',(old,new)),output,FUNCTIONS,1000,False,split=True,extra_args=extra,
                   allowed_warnings=POINTER_FRAMES)


if __name__=='__main__':
    main()
