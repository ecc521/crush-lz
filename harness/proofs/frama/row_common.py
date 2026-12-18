"""Text shared by the row-tier proofs: buffer and table footprints, the
table geometry, and the invariants a row decision keeps."""

PREFIX_END='static int zbm_bmprot('
BUF='state->buf_base+(0 .. state->buf_len-1)'
TAB='state->row_tab+(0 .. 262143)'
TAB2='state->row_tab2+(0 .. 65535)'
CAND='state->dp_cand+(0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1)'
POS='(state->preread+state->read)'

# zbm_encoder_row_geom (CBMC) checks row_geom against ZBM_ROW_TABLES_OK and
# the bucket bound below against zbm_row_bucket.
PREDICATES=r'''
/*@ predicate row_geom(integer ways, integer sh) = 16<=sh<=31 &&
     (ways==1 || ways==2 || ways==4 || (ways==8 && sh>=17) || (ways==16 && sh>=18));
 predicate live_counts{L}(zbm_usecnt_t *counts) =
     \forall integer k; 0<=k<ZBM_POSSIBLE_BMPROTS && k%4==3 ==> counts[k]==0;
 lemma cand_below: \forall integer b,c,s,q; 0<=q<s && b<c ==> b*s+q<c*s;
 lemma cand_above: \forall integer b,c,s,q; 0<=q && 0<=s && c<b ==> c*s+s<=b*s+q;
 lemma cand_range_ok: \forall integer b,s,q; 0<=b<ZBM_MAX_BITMAP_COUNT && 1<=s && 0<=q<s ==> 0<=b*s+q && b*s+q<ZBM_MAX_BITMAP_COUNT*s;
 predicate proof_table_ok{L}(uint8_t *tbl) = \forall integer k; 0<=k<ZBM_POSSIBLE_BMPROTS ==> tbl[k]<=14;
 predicate recorded{L}(struct zbm_compress_state *s, integer lo, integer hi) =
     \forall integer b; lo<=b<hi ==> s->dp_ncand[b]>=1;
 predicate cands_ok{L}(struct zbm_compress_state *s) =
     (\forall integer b; 0<=b<ZBM_MAX_BITMAP_COUNT ==> s->dp_ncand[b]<=s->dp_cand_stride) &&
     (\forall integer k,b; 0<=b<ZBM_MAX_BITMAP_COUNT && b*s->dp_cand_stride<=k<b*s->dp_cand_stride+s->dp_ncand[b] ==>
       8<=s->dp_cand[k]<=s->preread+8*b);
 lemma dp_cand_idx_ok{L}: \forall struct zbm_compress_state *s, integer b, q;
     cands_ok(s) && 0<=b<ZBM_MAX_BITMAP_COUNT && 0<=q<s->dp_ncand[b] && 1<=s->dp_cand_stride ==>
       0<=b*s->dp_cand_stride+q && b*s->dp_cand_stride+q<ZBM_MAX_BITMAP_COUNT*s->dp_cand_stride;
*/
'''

# The tables and candidate lists, and the fields every row decision reads.
TABLES_OK=r'''
 requires row_geom(state->row_ways,state->row_sh);
 requires \valid(TAB);
 requires state->row_tab2==\null || (18<=state->row_sh2<=31 && \valid(TAB2) && \separated(TAB2,state,BUF));
 requires state->dp_recording ==> 1<=state->dp_cand_stride<=255 && \valid(CAND) && \separated(CAND,state,BUF);
 requires state->dp_recording && state->row_tab2!=\null ==> \separated(CAND,TAB2);
'''.replace('TAB2',TAB2).replace('TAB',TAB).replace('CAND',CAND).replace('BUF',BUF)

# zbm_validate_params' row ranges.
ROW_PARAMS=r'''
 requires 0<=state->params.p.row.accept_diff<=8 && 0<=state->params.p.row.dist_cache_size<=8;
 requires 0<=state->params.p.row.scan_window<=CRUSHLZBITMAP_MAX_ROW_SCAN && state->params.p.row.scan_window%16==0;
 requires state->params.p.row.lookahead==0 || state->params.p.row.lookahead==1;
 requires state->params.p.row.lookahead==0 ==> state->params.p.row.scan_window<=32 && state->params.p.row.dist_cache_size<=4;
'''

GEOMETRY=r'''
 requires state->read<=state->decmp_len<=CRUSHLZBITMAP_CHUNK_SIZE;
 requires state->preread+state->decmp_len<=state->buf_len<=CRUSHLZBITMAP_MAX_SRC_SIZE;
 requires \base_addr(state->src)==\base_addr(state->buf_base);
 requires state->src-state->buf_base==@POS;
 requires \valid_read(BUF);
 requires \separated(state,BUF);
'''.replace('@POS',POS).replace('BUF',BUF)

# What a row decision keeps between blocks.
KEPT=r'''
 0<=state->bmp_cnt<=ZBM_MAX_BITMAP_COUNT &&
 8<=state->period && (@POS>=8 ==> state->period<=@POS) &&
 (\forall integer q; 0<=q<state->bmp_cnt ==> state->bitmaps[q].period_bytecnt<=2) &&
 (\forall integer q; 0<=q<ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q]<=state->bmp_cnt) &&
 live_counts(&state->usecnts[0]) && (state->dp_recording ==> cands_ok(state))'''.replace('@POS',POS)


def row_defines(source):
    """The row tier's own macros, defined past PREFIX_END."""
    names=('ZBM_ROW2_BITS','ZBM_ROW2_WAYS','ZBM_ROW2_BYTES','ZBM_ROW_KEY_BYTES','ZBM_ROW_KEY2_BYTES')
    lines=[l for l in source.splitlines() if any(l.startswith('#define '+n+' ') for n in names)]
    assert len(lines)==len(names),lines
    return '\n'.join(lines)+'\n#define ZBM_STAT(i) ((void)0)\n'

# Every state field a chunk builder may write; the rest (params, the
# per-call counters, the buffer and the carved table pointers) it keeps.
SCRATCH=('state->src,state->read,state->written,state->dest,state->dest_end,state->period,'
         'state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],state->bmp_cnt,'
         'state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],state->key_usecnts[0 .. (3<<8)-1],state->top_bitmaps[0 .. ZBM_BITMAP_COUNT-1],'
         'state->bmap_num_tbl[0 .. ZBM_POSSIBLE_BMPROTS-1],state->bmap_nums[0 .. ZBM_MAX_BITMAP_COUNT+15],'
         'state->run_bnd[0 .. 64],state->run_long[0 .. 64],state->best,state->best_size,'
         'state->is_top_estimate[0 .. ZBM_POSSIBLE_BMPROTS-1],state->meta_scratch[0 .. ZBM_META_SCRATCH_SIZE-1],'
         'state->index_pos,state->index_live,state->row_tab[0 .. 262143],state->row_epoch,state->row_mru,state->row_mru2,'
         'state->row_next_diff,state->row_sh,state->row_ways,state->row_sh2,'
         'state->dp_ncand[0 .. ZBM_MAX_BITMAP_COUNT-1],state->dp_chosen[0 .. ZBM_MAX_BITMAP_COUNT-1],'
         'state->dp_argmin_row[0 .. ZBM_MAX_BITMAP_COUNT-1],state->dp_recording,state->dp_lists_ready,state->dp_nblocks')
