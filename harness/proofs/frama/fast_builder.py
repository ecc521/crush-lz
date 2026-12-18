#!/usr/bin/env python3
"""Fast builder: zbm_build_metadata_fast and zbm_build_compressed_chunk_fast
composed from proved contracts.

The callees run as the contracts their own targets prove: the block loop
(fast_loop.py), the tail loop (fast_compose.py), the numbers and area 2
(fast_meta2.py), the top table, number table, selector and trailing writers
(build_metadata.py's models), and zbm_fast_prepare_index (its CBMC target).
The staging area past the fast table is a cell of CHUNK_SIZE + 8 bytes of its
own, as the zbm_fast_stage_fits size check in the source and the loop's
table bound guarantee. The compressed-chunk header is a cell of its own over the
reserved header bytes. memcpy is a byte contract; the two clears are
contracts that zero their arrays.
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode=True
import build_metadata,fast_compose,fast_loop,fast_meta2
from wp_common import POINTER_FRAMES, verify
from rewrite_check import Rewrite
from row_common import SCRATCH

PREFIX_END='static int zbm_bmprot('
DEST='state->dest+(0 .. state->dest_end-state->dest-1)'
BUF='state->buf_base+(0 .. state->buf_len-1)'
BOUND='UINT32_MAX-4*ZBM_MAX_BITMAP_COUNT-ZBM_BITMAP_BYTECNT'

META_FIELDS=('&state->dest,&state->dest_end,&state->written,&state->bmp_cnt,'
             'state->bitmaps+(0 .. ZBM_MAX_BITMAP_COUNT-1),state->periods+(0 .. ZBM_MAX_BITMAP_COUNT-1),'
             'state->usecnts+(0 .. ZBM_POSSIBLE_BMPROTS-1),state->key_usecnts+(0 .. (3<<8)-1),'
             'state->top_bitmaps+(0 .. ZBM_BITMAP_COUNT-1),'
             'state->bmap_num_tbl+(0 .. ZBM_POSSIBLE_BMPROTS-1),state->bmap_nums+(0 .. ZBM_MAX_BITMAP_COUNT+15),'
             'state->run_bnd+(0 .. 64),state->run_long+(0 .. 64)')

META_CONTRACT=r'''
/*@ requires \valid(state) && \valid(hdr);
 requires \base_addr(state->dest)==\base_addr(state->dest_end);
 requires 0<=state->dest_end-state->dest<=0x1000000000000;
 requires \valid(state->dest) || \valid(state->dest-1);
 requires \valid(DEST);
 requires \separated(state,DEST);
 requires \separated(hdr,state,DEST);
 requires \separated(META_FIELDS,DEST);
 requires 0<=state->bmp_cnt<=ZBM_MAX_BITMAP_COUNT;
 requires \forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2;
 requires len1<=2*state->bmp_cnt;
 requires \valid_read(m1+(0 .. len1-1));
 requires \separated(m1+(0 .. len1-1),DEST);
 requires state->written+(state->dest_end-state->dest)<=BOUND;
 assigns state->dest,state->written,state->dest[0 .. state->dest_end-state->dest-1],
  state->top_bitmaps[0 .. ZBM_BITMAP_COUNT-1],state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],
  state->bmap_num_tbl[0 .. ZBM_POSSIBLE_BMPROTS-1],state->bmap_nums[0 .. ZBM_MAX_BITMAP_COUNT+15],
  state->run_bnd[0 .. 64],state->run_long[0 .. 64],hdr->meta_off_1,hdr->meta_off_2,hdr->meta_off_3;
 ensures \result==0 || \result==ZBM_CANT_COMPRESS;
 ensures \base_addr(state->dest)==\base_addr(\old(state->dest));
 ensures state->written==\old(state->written)+(state->dest-\old(state->dest));
 ensures 0<=state->dest-\old(state->dest) && 0<=state->dest_end-state->dest;
*/
'''.replace('DEST',DEST).replace('META_FIELDS',META_FIELDS).replace('BOUND',BOUND)

COPY=r'''
/* memcpy on bytes. */
/*@ requires \valid(d+(0 .. n-1)) && \valid_read(s+(0 .. n-1));
 requires \separated(d+(0 .. n-1),s+(0 .. n-1));
 assigns d[0 .. n-1] \from s[0 .. n-1];
*/
void proof_copy(uint8_t *d,const uint8_t *s,size_t n);
#define memcpy(d,s,n) proof_copy(d,s,n)
'''

FOLD=r'''
/* The fold index, as the zbm_encoder_bmprot CBMC target checks it. */
/*@ requires key<(3<<8); assigns \nothing; ensures \result==4*(key%256)+key/256; */
unsigned proof_fold_index(unsigned key);
'''

ZERO_USECNTS=r'''
/*@ requires \valid(state);
 assigns state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1];
 ensures \forall integer k; 0<=k<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[k]==0;
*/
void proof_zero_usecnts(struct zbm_compress_state *state);
'''


def models(source):
    """The writer and table contracts build_metadata.py composes."""
    g=build_metadata.generate(source)
    prefix=source[:source.index(PREFIX_END)]
    return g[len(prefix):g.index('\n    /*@ requires \\valid(state) && \\valid(hdr);')]


def meta2_decl():
    return (fast_meta2.CONTRACT+
            'static uint8_t *zbm_fast_nums_meta2(struct zbm_compress_state *state, uint8_t *d2, const uint8_t *d2_end);\n')


def metadata_text(source):
    a=source.index('static int zbm_build_metadata_fast(')
    b=source.index('/*\n * Every chunk starts a new epoch',a)
    body=source[a:b]
    global METADATA_SUBS
    sub=METADATA_SUBS=[('state->usecnts[(key & 0xffu) << 2 | key >> 8]','state->usecnts[proof_fold_index(key)]'),
         ('    memset(state->usecnts, 0, sizeof(state->usecnts));\n',
          '    proof_zero_usecnts(state);\n'),
         ('    for(key = 0; key < (3u << 8); ++key)\n        state->usecnts[',
          r'''    /*@ loop invariant 0<=key<=(3<<8);
     loop invariant live_counts(&state->usecnts[0]);
     loop assigns key,state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1];
     loop variant (3<<8)-key;
     */
    for(key = 0; key < (3u << 8); ++key)
        state->usecnts['''),
         ('    for(key = 0; key < ZBM_POSSIBLE_BMPROTS; ++key)\n        len2 +=',
          r'''    /*@ loop invariant 0<=key<=ZBM_POSSIBLE_BMPROTS && 0<=len2<=65535*key;
     loop assigns key,len2;
     loop variant ZBM_POSSIBLE_BMPROTS-key;
     */
    for(key = 0; key < ZBM_POSSIBLE_BMPROTS; ++key)
        len2 +=''')]
    for old,new in sub:
        assert body.count(old)==1,old
        body=body.replace(old,new)
    return body


def generate_metadata(source,mutant=None):
    prefix=source[:source.index(PREFIX_END)]
    g=(prefix+'static const uint8_t zbm_pack_row[256][16];\n'+models(source)+COPY+FOLD+ZERO_USECNTS+
       meta2_decl()+META_CONTRACT+metadata_text(source))
    if mutant:
        old,new=mutant
        assert g.count(old)==1,old
        g=g.replace(old,new)
    return g


META_MUTANTS=[
    ('meta_no_room_check','    if((ptrdiff_t)len1 + len2 + 8 > state->dest_end - state->dest)\n        return ZBM_CANT_COMPRESS;\n',''),
    ('meta_null_ignored','    if(!d2)\n        return ZBM_CANT_COMPRESS;\n',''),
]


LIT_ROOM='CRUSHLZBITMAP_CHUNK_SIZE+7'
HDR='sizeof(struct zbm_chunk_hdr)'
OUT='state->dest-HDR+(0 .. state->dest_end-state->dest+HDR-1)'.replace('HDR',HDR)
BUILDER_CONTRACT=r"""
/*@ requires \valid(state);
 requires state->read==0 && HDR<=state->written;
 requires state->dp_recording==0;
 requires \base_addr(state->dest)==\base_addr(state->dest_end);
 requires 0<=state->dest_end-state->dest<=0x1000000000000;
 requires \valid(OUT);
 requires \separated(state,OUT);
 requires state->decmp_len<=CRUSHLZBITMAP_CHUNK_SIZE;
 requires state->preread+state->decmp_len<=UINT32_MAX-8;
 requires \base_addr(state->src)==\base_addr(state->buf_base);
 requires state->src-state->buf_base==state->preread;
 requires \valid_read(state->src) || \valid_read(state->src-1) || state->src==\null;
 requires state->preread+state->decmp_len<=state->buf_len<=0x1000000000000;
 requires \valid_read(BUF);
 requires \separated(state,BUF) && \separated(OUT,BUF);
 requires \separated(&proof_hdr_cell,proof_stage_cell+(0 .. LIT_ROOM),state,OUT,BUF);
 requires CRUSHLZBITMAP_MIN_FAST_HASH_BITS<=state->params.p.fast.hash_bits<=CRUSHLZBITMAP_MAX_FAST_HASH_BITS;
 requires 0<=state->params.p.fast.skip_shift<=11;
 requires state->written+(state->dest_end-state->dest)<=BOUND-64;
 assigns @SCRATCH,state->dest[-HDR .. state->dest_end-state->dest-1],proof_hdr_cell,proof_stage_cell[0 .. LIT_ROOM];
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
""".replace('@SCRATCH',SCRATCH).replace('OUT',OUT).replace('HDR',HDR).replace('BUF',BUF).replace('BOUND',BOUND).replace('LIT_ROOM',LIT_ROOM)

STATE_FIELDS=('&state->src,&state->read,&state->bmp_cnt,&state->period,&state->preread,&state->decmp_len,'
              '&state->buf_base,&state->buf_len,&state->row_sh,&state->row_epoch,&state->params,'
              '&state->dest,&state->dest_end,&state->written,'
              'state->bitmaps+(0 .. ZBM_MAX_BITMAP_COUNT-1),state->key_usecnts+(0 .. (3<<8)-1),'
              'state->row_tab+(0 .. 65535),state->meta_scratch+(0 .. ZBM_META_SCRATCH_SIZE-1)')

BUILDER_MODELS=r"""
/*@ requires n==(3<<8)*sizeof(*d) && value==0 && \valid(d+(0 .. (3<<8)-1));
 assigns d[0 .. (3<<8)-1];
 ensures \forall integer q; 0<=q<(3<<8) ==> d[q]==0;
*/
void proof_zero_keys(zbm_usecnt_t *d,int value,size_t n);
/* zbm_fast_prepare_index as its CBMC target proves it. */
/*@ requires \valid(state);
 requires CRUSHLZBITMAP_MIN_FAST_HASH_BITS<=state->params.p.fast.hash_bits<=CRUSHLZBITMAP_MAX_FAST_HASH_BITS;
 requires chunk_start<=UINT32_MAX-8 && chunk_start<=state->buf_len<=0x1000000000000;
 requires \valid_read(state->buf_base+(0 .. state->buf_len-1));
 assigns state->row_sh,state->row_ways,state->row_epoch,state->row_tab[0 .. 65535];
 ensures 32-CRUSHLZBITMAP_MAX_FAST_HASH_BITS<=state->row_sh<=32-CRUSHLZBITMAP_MIN_FAST_HASH_BITS+1;
*/
void zbm_fast_prepare_index(struct zbm_compress_state *state,uint32_t chunk_start);
/* The bytes past the fast table, which zbm_fast_stage_fits sizes, as a
 * cell of its own: the fast loop's table stops below them. */
uint8_t proof_stage_cell[LIT_ROOM+1];
/*@ assigns \result \from state;
 ensures \result==&proof_stage_cell[0];
*/
uint8_t *proof_stage(struct zbm_compress_state *state);
/* The compressed-chunk header over its reserved destination bytes, as a
 * cell of its own: nothing else reads or writes those bytes. */
struct zbm_cmp_chunk_hdr proof_hdr_cell;
/*@ requires \valid(p+(0 .. sizeof(struct zbm_cmp_chunk_hdr)-1));
 assigns \result \from p;
 ensures \result==&proof_hdr_cell;
*/
struct zbm_cmp_chunk_hdr *proof_hdr_at(uint8_t *p);
""".replace('LIT_ROOM',LIT_ROOM).replace('STATE_FIELDS',STATE_FIELDS).replace('HDR',HDR)


def tail_decl(source):
    g=fast_compose.generate_loop(source)
    pos=g.index('static void proof_fast_tail_loop(');start=g.rfind('/*@',0,pos);end=g.index('\n',pos)
    return g[start:end]+';\n'


def builder_text(source):
    a=source.index('static int zbm_build_compressed_chunk_fast(')
    b=source.index('/* ------------------------------------------------------------------ */',a)
    body=source[a:b]
    global BUILDER_SUBS
    sub=BUILDER_SUBS=[('    hdr = (struct zbm_cmp_chunk_hdr *)state->dest;','    hdr = proof_hdr_at(state->dest);'),
         ('    memset(state->key_usecnts, 0, sizeof(state->key_usecnts));','    proof_zero_keys(state->key_usecnts, 0, sizeof(state->key_usecnts));'),
         ('(uint8_t *)(state->row_tab + ZBM_FAST_TAB_ENTRIES)','proof_stage(state)'),
         ('    while(state->read < state->decmp_len)\n        zbm_fast_tail_block(state, &lit);','    proof_fast_tail_loop(state, &lit);')]
    for old,new in sub:
        assert body.count(old)==1,old
        body=body.replace(old,new)
    return body


def generate_builder(source,mutant=None):
    prefix=source[:source.index(PREFIX_END)]
    a=source.index('static const uint8_t zbm_popcount8_table[256] = {')
    g=(prefix+'static const uint8_t zbm_pack_row[256][16];\n'+source[a:source.index('};',a)+2]+'\n'+
       COPY+BUILDER_MODELS+tail_decl(source)+
       fast_loop.CONTRACT+'static void zbm_fast_loop(struct zbm_compress_state *state, uint8_t **litp, uint8_t **m1p);\n'+
       ZERO_USECNTS.replace('proof_zero_usecnts','proof_unused_zero')+
       META_CONTRACT+'static int zbm_build_metadata_fast(struct zbm_compress_state *state, struct zbm_cmp_chunk_hdr *hdr,\n'
       '                                   const uint8_t *m1, size_t len1);\n'+
       '#define ZBM_BUILDER_ENSURES(s)\n'+BUILDER_CONTRACT+builder_text(source))
    if mutant:
        old,new=mutant
        assert g.count(old)==1,old
        g=g.replace(old,new)
    return g


BUILDER_MUTANTS=[
    ('builder_room_off_by_one','room >= state->decmp_len + 8 ? state->dest','room >= state->decmp_len + 7 ? state->dest'),
    ('builder_no_short_first','        if(state->decmp_len < 8)\n            return ZBM_CANT_COMPRESS;\n',''),
    ('builder_no_lit_check','    if((size_t)(lit - lit0) > room)\n        return ZBM_CANT_COMPRESS;\n',''),
]


def declared_rewrites(name):
    if name=='metadata':
        return {'zbm_build_metadata_fast':Rewrite('the usecnts memset and the key fold index are contracts (proof_zero_usecnts: zeroes the '
            'array; proof_fold_index: the exact fold expression, CBMC zbm_encoder_count_fold); the rest are loop annotations',
            subs=list(METADATA_SUBS))}
    return {'zbm_build_compressed_chunk_fast':Rewrite('header pointer, key-count memset and staging pointer through contracts; the tail '
            'loop called through proof_fast_tail_loop (the slice frama/fast_compose.py proves)',subs=list(BUILDER_SUBS))}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--only',choices=('metadata','builder'))
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-fast-builder');output.mkdir(parents=True,exist_ok=True)
    funcs=['zbm_u32_to_u24','zbm_build_metadata_fast']
    if args.only in (None,'metadata'):
        verify('build_metadata_fast',generate_metadata(source),output,funcs,196,split=True,transformed=declared_rewrites('metadata'))
        if args.mutants:
            for tag,old,new in META_MUTANTS:
                verify(tag,generate_metadata(source,(old,new)),output,funcs,150,False,split=True)
    if args.only in (None,'builder'):
        verify('build_chunk_fast',generate_builder(source),output,['zbm_build_compressed_chunk_fast'],1464,split=True,timeout=120,
               allowed_warnings=POINTER_FRAMES,transformed=declared_rewrites('builder'))
        if args.mutants:
            for tag,old,new in BUILDER_MUTANTS:
                verify(tag,generate_builder(source,(old,new)),output,['zbm_build_compressed_chunk_fast'],1000,False,split=True,
                       allowed_warnings=POINTER_FRAMES)


if __name__=='__main__':
    main()
