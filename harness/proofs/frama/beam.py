#!/usr/bin/env python3
"""Shipping beam tier: the key sort, zbm_beam_select, the per-block trial
generation, zbm_decide_chunk_beam and zbm_build_compressed_chunk_beam.

The wide selection packs each trial's index into its key's low ten bits
(proof_beam_key, checked by the zbm_encoder_bmprot CBMC target); the
partition, quickselect and sort only move keys, so a ghost bound on that
field survives them. The partition's scans stay in range on the median's
witnesses. The block body (proof_beam_trials, the source text verbatim)
keeps every table index in its mask and every chain link below its own
slot. A ghost array of beam widths per block bounds the backtrack. The
recording pass, the scoring and the commit are the row and DP proofs'
contracts (frama/row_chunk.py, frama/dp.py); the bitmap numbers the scorer
leaves are at most 14 (frama/build_metadata.py).
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode=True
from wp_common import POINTER_FRAMES, verify
from row_common import PREFIX_END, BUF, TAB2, PREDICATES, row_defines
from rewrite_check import Rewrite
import row_chunk, dp, literal_writer, snapshot_values, score_trial, build_metadata

NT='(2*(255+CRUSHLZBITMAP_MAX_BEAM_WIDTH))'
CAND='state->dp_cand+(0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1)'
TRACE='state->beam_trace+(0 .. ZBM_MAX_BITMAP_COUNT*state->params.p.beam.beam_width-1)'
SEEN='state->beam_seen+(0 .. (1<<ZBM_BEAM_SEEN_BITS)-1)'
FIRST='(state->preread==0 ? 1 : 0)'

KEYS=r'''
/*@ predicate keys_ok{L}(uint64_t *a, integer lo, integer hi, integer b) =
      \forall integer x; lo<=x<=hi ==> a[x]%1024<b;
*/
/* Half a non-negative sum, as the zbm_encoder_bmprot CBMC target checks it. */
/*@ requires x>=0; assigns \nothing; ensures \result==x/2; */
int proof_half(int x);
'''

PARTITION=r'''
/*@ requires 0<=lo<hi<=(2*(255+CRUSHLZBITMAP_MAX_BEAM_WIDTH)) && \valid(a+(lo .. hi)) && \valid(ip) && \valid(jp);
 requires \separated(a+(lo .. hi),ip,jp);
 requires keys_ok(a,lo,hi,proof_key_bound);
 assigns a[lo .. hi],*ip,*jp;
 ensures lo<=*ip<=hi+1 && lo-1<=*jp<=hi;
 ensures keys_ok(a,lo,hi,proof_key_bound);
*/
'''

SELECT_U64=r'''
/*@ requires 1<=k<=n<=(2*(255+CRUSHLZBITMAP_MAX_BEAM_WIDTH)) && \valid(a+(0 .. n-1)) && keys_ok(a,0,n-1,proof_key_bound);
 assigns a[0 .. n-1];
 ensures keys_ok(a,0,n-1,proof_key_bound);
*/
'''

SORT_U64=r'''
/*@ requires 1<=n<=(2*(255+CRUSHLZBITMAP_MAX_BEAM_WIDTH)) && \valid(a+(0 .. n-1)) && keys_ok(a,0,n-1,proof_key_bound);
 assigns a[0 .. n-1];
 ensures keys_ok(a,0,n-1,proof_key_bound);
*/
'''

SAME=r'''/*@ predicate same_node_p{L}(struct zbm_beam_node *x, struct zbm_beam_node *y) =
      x->cost==y->cost && x->period==y->period && x->key==y->key && x->run==y->run && x->parent==y->parent;
*/
/*@ predicate same_node(struct zbm_beam_node x, struct zbm_beam_node y) =
      x.cost==y.cost && x.period==y.period && x.key==y.key && x.run==y.run && x.parent==y.parent;
*/
'''

NODE_MODELS=r'''
/* The packed key and its index field, as the zbm_encoder_bmprot CBMC target checks them. */
/*@ requires 0<=cost<16777216 && run<8192 && 0<=k<1024; assigns \nothing; ensures \result%1024==k; */
uint64_t proof_beam_key(long cost, uint16_t run, uint16_t period, int k);
/*@ assigns \nothing; ensures \result==x%1024; */
unsigned proof_key_index(uint64_t x);
'''

BEAM_SELECT=r'''
/*@ requires 1<=width<=CRUSHLZBITMAP_MAX_BEAM_WIDTH && 1<=nt<=@NT;
 requires \valid_read(trials+(0 .. nt-1)) && \valid(out+(0 .. width-1));
 requires \separated(trials+(0 .. nt-1),out+(0 .. width-1));
 requires \forall integer k; 0<=k<nt ==> 0<=trials[k].cost<16777216 && trials[k].run<8192;
 assigns out[0 .. width-1];
 ensures 1<=\result<=width && \result<=nt;
 ensures \forall integer j; 0<=j<\result ==> \exists integer k; 0<=k<nt &&
   out[j].cost==\old(trials[k].cost) && out[j].period==\old(trials[k].period) &&
   out[j].key==\old(trials[k].key) && out[j].run==\old(trials[k].run) &&
   out[j].parent==\old(trials[k].parent);
*/
'''.replace('@NT',NT)

CMP=r'''
/*@ requires \valid_read(x) && \valid_read(y); assigns \nothing; */
'''

# The previous block's survivors, and a trial of block i.
PREV_OK=r'''(\forall integer j; 0<=j<np ==> 8<=prev[j].period && 0<=prev[j].cost<=92*(i-first) &&
   prev[j].run<=i && (prev[j].key<=14 ==> 1<=prev[j].run) && (prev[j].key<=14 || prev[j].key==1023))'''
TRIAL_OK=r'''(8<=T.period<=state->preread+8*i && 0<=T.cost<=92*(i-first+1) && T.parent<np &&
   T.key<=14 && 1<=T.run<=i+1)'''

GEOM=dp.GEOM

TRIALS=r'''
/*@ requires \valid(state);
 GEOM
 requires first==FIRST && first<=i<ZBM_MAX_BITMAP_COUNT && 8*i<state->decmp_len;
 requires 1<=width<=CRUSHLZBITMAP_MAX_BEAM_WIDTH && 1<=np<=width;
 requires \valid_read(prev+(0 .. np-1)) && PREV_OK;
 requires \valid(seen+(0 .. (1<<ZBM_BEAM_SEEN_BITS)-1)) && \valid(trials+(0 .. @NT-1));
 requires 1<=state->dp_cand_stride<=255 && \valid_read(CAND) && state->dp_ncand[i]<=state->dp_cand_stride;
 requires \separated(seen+(0 .. (1<<ZBM_BEAM_SEEN_BITS)-1),trials+(0 .. @NT-1),prev+(0 .. np-1),state,BUF,CAND);
 requires \separated(trials+(0 .. @NT-1),prev+(0 .. np-1),state,BUF,CAND);
 requires proof_table_ok(&state->bmap_num_tbl[0]);
 assigns seen[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1],trials[0 .. @NT-1];
 ensures 0<=\result<=2*(state->dp_ncand[i]+np);
 ensures \forall integer k; 0<=k<\result ==> TRIAL;
*/
'''.replace('GEOM',GEOM.strip()).replace('FIRST',FIRST).replace('PREV_OK',PREV_OK).replace('@NT',NT) \
   .replace('CAND',CAND).replace('BUF',BUF).replace('TRIAL',TRIAL_OK.replace('T.','trials[k].'))

TRIAL_MODELS=r'''
/*@ requires 1<=len<ZBM_MAX_BITMAP_COUNT; assigns \nothing; ensures \result==0 || \result==1; */
static int zbm_nibble_extend_delta(int len);
/* Masks and slot hashes, as the zbm_encoder_bmprot CBMC target checks them. */
/*@ assigns \nothing; ensures \result<=m; */
unsigned proof_and(unsigned x, unsigned m);
/*@ assigns \nothing; ensures \result<(1<<ZBM_BEAM_SEEN_BITS); */
unsigned proof_seen_slot(uint16_t p);
/*@ requires 1<=pbc<=2; assigns \nothing; ensures \result==bm+256*pbc; */
unsigned proof_bmkey(uint8_t bm, int pbc);
/*@ requires 1<=width<=CRUSHLZBITMAP_MAX_BEAM_WIDTH && \valid(d+(0 .. 4*width-1));
 assigns d[0 .. 4*width-1];
 ensures \forall integer h; 0<=h<4*width ==> d[h]==0;
*/
static void proof_zero_pkeys(uint16_t *d, int width);
/*@ requires \valid(b+(0 .. 15));
 assigns b[0 .. 15][0 .. 1][0 .. 1];
 ensures \forall integer x,y,z; 0<=x<16 && 0<=y<2 && 0<=z<2 ==> b[x][y][z]==-1;
*/
static void proof_fill_bonus(int b[16][2][2]);
'''

BONUS_OK=r'''(\forall integer x,y,z; 0<=x<16 && 0<=y<2 && 0<=z<2 ==> -1<=bonus[x][y][z]<J)'''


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


def fn(source,name,end):
    a=source.index(name);return source[a:source.index(end,a)]


def sort_text(source):
    section('zbm_partition_u64')
    part=fn(source,'static inline void zbm_partition_u64(','/* Moves the @k least keys')
    part=sub(part,'int *jp)','int *jp) /*@ ghost (int proof_key_bound) */')
    part=sub(part,'a[(lo + hi) >> 1]','a[proof_half(lo + hi)]')
    part=sub(part,'    int i = lo, j = hi;\n',
             '    int i = lo, j = hi;\n'
             '    /*@ ghost int wi = piv==x ? lo : (piv==y ? (lo+hi)/2 : hi); */\n'
             '    /*@ ghost int wj = wi; */\n')
    part=sub(part,'    while(i <= j) {\n        while(a[i] < piv) ++i;\n        while(a[j] > piv) --j;\n',
             r'''    /*@ loop invariant lo<=i<=hi+1 && lo-1<=j<=hi;
     loop invariant i<=j ==> i<=wi<=hi && a[wi]>=piv && lo<=wj<=j && a[wj]<=piv;
     loop invariant keys_ok(a,lo,hi,proof_key_bound);
     loop assigns i,j,wi,wj,a[lo .. hi];
     */
    while(i <= j) {
        /*@ loop invariant lo<=i<=wi && wi<=hi && a[wi]>=piv;
         loop assigns i;
         loop variant wi-i;
         */
        while(a[i] < piv) ++i;
        /*@ loop invariant wj<=j<=hi && lo<=wj && a[wj]<=piv;
         loop assigns j;
         loop variant j-wj;
         */
        while(a[j] > piv) --j;
''')
    part=sub(part,'            a[j--] = t;\n','            a[j--] = t;\n            /*@ ghost wi = j + 1; wj = i - 1; */\n')
    section('')
    sel=fn(source,'static void zbm_select_u64(','/* Sorts @a[0..n) ascending')
    sel=sub(sel,'int k)','int k) /*@ ghost (int proof_key_bound) */')
    sel=sub(sel,'zbm_partition_u64(a, lo, hi, &i, &j);','zbm_partition_u64(a, lo, hi, &i, &j) /*@ ghost (proof_key_bound) */;')
    sel=sub(sel,'    while(lo < hi) {',r'''    /*@ loop invariant 0<=lo && hi<=n-1 && keys_ok(a,0,n-1,proof_key_bound);
     loop assigns lo,hi,i,j,a[0 .. n-1];
     */
    while(lo < hi) {''')
    srt=fn(source,'static void zbm_sort_u64(','/*\n * The @width best of @nt trials')
    srt=sub(srt,'int n)','int n) /*@ ghost (int proof_key_bound) */')
    srt=sub(srt,'zbm_partition_u64(a, lo, hi, &i, &j);','zbm_partition_u64(a, lo, hi, &i, &j) /*@ ghost (proof_key_bound) */;')
    inv=r'''0<=sp<=62 && sp%2==0 && 0<=lo && -1<=hi<=n-1 &&
       (\forall integer t; 0<=t<sp ==> (t%2==0 ==> 0<=stack[t]<=n) && (t%2==1 ==> -1<=stack[t]<=n-1)) &&
       keys_ok(a,0,n-1,proof_key_bound)'''
    srt=sub(srt,'    for(;;) {\n',f'''    /*@ loop invariant {inv};
     loop assigns sp,lo,hi,i,j,stack[0 .. 63],a[0 .. n-1];
     */
    for(;;) {{
''')
    srt=sub(srt,'        while(hi - lo > 16',f'''        /*@ loop invariant {inv};
         loop assigns sp,lo,hi,i,j,stack[0 .. 63],a[0 .. n-1];
         */
        while(hi - lo > 16''')
    srt=sub(srt,'    for(i = 1; i < n; ++i) {',r'''    /*@ loop invariant 1<=i<=n && keys_ok(a,0,n-1,proof_key_bound);
     loop assigns i,j,a[0 .. n-1];
     loop variant n-i;
     */
    for(i = 1; i < n; ++i) {''')
    srt=sub(srt,'        for(j = i; j > 0 && a[j - 1] > v; --j)',r'''        /*@ loop invariant 0<=j<=i && keys_ok(a,0,n-1,proof_key_bound) && v%1024<proof_key_bound;
         loop assigns j,a[1 .. i];
         loop variant j;
         */
        for(j = i; j > 0 && a[j - 1] > v; --j)''')
    return (PARTITION+part.replace('static inline void','static void',1)+SELECT_U64+sel+SORT_U64+srt)


def preamble(source):
    g=source[:source.index(PREFIX_END)]+PREDICATES+row_defines(source)+dp.dp_defines(source)
    lw=literal_writer.generate(source)
    g+=lw[lw.index('/*@ logic integer consumed('):lw.index('*/',lw.index('/*@ logic integer consumed('))+3]+'\n'
    g+=r'''/*@ assigns \nothing; ensures 0 <= \result <= 8; ensures \result==pc(v); */ static uint8_t zbm_popcount8(uint8_t v);
'''
    a=source.index('struct zbm_beam_node {')
    g+=source[a:source.index('};',a)+3]
    return g+KEYS+SAME+dp.HELPERS


def generate_sort(source):
    return preamble(source)+sort_text(source)


def decls_sort(source):
    return (PARTITION+'static void zbm_partition_u64(uint64_t *a, int lo, int hi, int *ip, int *jp) /*@ ghost (int proof_key_bound) */;\n'+
            SELECT_U64+'static void zbm_select_u64(uint64_t *a, int n, int k) /*@ ghost (int proof_key_bound) */;\n'+
            SORT_U64+'static void zbm_sort_u64(uint64_t *a, int n) /*@ ghost (int proof_key_bound) */;\n')


def select_text(source):
    cmp=fn(source,'static int zbm_beam_cmp(','/* Adds @p to the block')
    section('zbm_beam_select')
    body=fn(source,'static int zbm_beam_select(','/* Carry competitive periods')
    body=sub(body,'''        keys[k] = (uint64_t)trials[k].cost << 39 | (uint64_t)(8191u - trials[k].run) << 26 |
                  (uint64_t)trials[k].period << 10 | (unsigned)k;''',
             '        keys[k] = proof_beam_key(trials[k].cost, trials[k].run, trials[k].period, k);')
    body=sub(body,'        out[j] = trials[keys[j] & 1023];','        out[j] = trials[proof_key_index(keys[j])];')
    body=sub(body,'    n = nt < width ? nt : width;\n','    n = nt < width ? nt : width;\n    /*@ ghost int proof_key_bound = nt; */\n')
    body=sub(body,'        zbm_select_u64(keys, nt, width);','        zbm_select_u64(keys, nt, width) /*@ ghost (proof_key_bound) */;')
    body=sub(body,'    zbm_sort_u64(keys, n);','    zbm_sort_u64(keys, n) /*@ ghost (proof_key_bound) */;')
    org=r'''0<=proof_org[x]<nt && same_node_p(&out[x],&trials[proof_org[x]])'''
    fields=r'''out[x].cost==trials[proof_org[x]].cost && out[x].period==trials[proof_org[x]].period && out[x].key==trials[proof_org[x]].key && out[x].run==trials[proof_org[x]].run && out[x].parent==trials[proof_org[x]].parent'''
    def eq_out(lbl):
        return ' && '.join(
            [f'proof_org[x]==\\at(proof_org[x],{lbl})'] +
            [f'out[x].{f}==\\at(out[x].{f},{lbl})' for f in ('cost','period','key','run','parent')])
    def eq_tr(lbl):
        return ' && '.join(
            [f'trials[proof_org[x]].{f}==\\at(trials[proof_org[x]].{f},{lbl})' for f in ('cost','period','key','run','parent')])
    def tr_all(lbl):
        return ' && '.join(
            [f'trials[y].{f}==\\at(trials[y].{f},{lbl})' for f in ('cost','period','key','run','parent')])
    body=sub(body,'    int n, j, k;\n','    int n, j, k;\n    /*@ ghost int proof_org[CRUSHLZBITMAP_MAX_BEAM_WIDTH]; */\n')
    body=sub(body,'        for(k = 0; k < nt; ++k) {\n            j = n;',f'''        /*@ loop invariant 0<=k<=nt && 0<=n<=width && n<=k && (k>=1 ==> n>=1);
         loop invariant \\forall integer x; 0<=x<n ==> {org};
         loop assigns k,j,n,out[0 .. width-1],proof_org[0 .. width-1];
         loop variant nt-k;
         */
        for(k = 0; k < nt; ++k) {{
            j = n;''')
    body=sub(body,'            while(j > 0 && zbm_beam_cmp(&trials[k], &out[j - 1]) < 0) {',f'''            /*@ loop invariant 0<=j<n;
             loop invariant \\forall integer x; 0<=x<j ==> {org};
             loop invariant \\forall integer x; j<x<n ==> {org};
             loop assigns j,out[0 .. width-1],proof_org[0 .. width-1];
             loop variant j;
             */
            while(j > 0 && zbm_beam_cmp(&trials[k], &out[j - 1]) < 0) {{''')
    body=sub(body,'                out[j] = out[j - 1];\n',
             '                /*@ assert \\forall integer x; 0<=x<n && x!=j ==> \\separated(&out[x],&out[j]); */\n'
             '                out[j] = out[j - 1];\n'
             '                /*@ ghost proof_org[j] = proof_org[j - 1]; */\n'
             f'                /*@ assert \\forall integer y; 0<=y<nt ==> {tr_all("LoopCurrent")}; */\n'
             f'                /*@ assert \\forall integer x; j<x<n ==> {eq_out("LoopCurrent")}; */\n'
             f'                /*@ assert \\forall integer x; j<x<n ==> {eq_tr("LoopCurrent")}; */\n'
             f'                /*@ assert \\forall integer x; j<x<n ==> {fields}; */\n'
             f'                /*@ assert \\forall integer x; j<x<n ==> {org}; */\n'
             f'                /*@ assert \\forall integer x; 0<=x<j-1 ==> {eq_out("LoopCurrent")}; */\n'
             f'                /*@ assert \\forall integer x; 0<=x<j-1 ==> {eq_tr("LoopCurrent")}; */\n'
             f'                /*@ assert \\forall integer x; 0<=x<j-1 ==> {fields}; */\n'
             f'                /*@ assert \\forall integer x; 0<=x<j-1 ==> {org}; */\n'
             f'                /*@ assert {org.replace("[x]","[j]")}; */\n')
    body=sub(body,'            out[j] = trials[k];\n',
             '            /*@ assert \\forall integer x; 0<=x<n && x!=j ==> \\separated(&out[x],&out[j]); */\n'
             '            /*@ ghost proof_pre_put: ; */\n'
             '            out[j] = trials[k];\n'
             '            /*@ ghost proof_org[j] = k; */\n'
             f'            /*@ assert \\forall integer y; 0<=y<nt ==> {tr_all("proof_pre_put")}; */\n'
             f'            /*@ assert \\forall integer x; 0<=x<j ==> {eq_out("proof_pre_put")}; */\n'
             f'            /*@ assert \\forall integer x; 0<=x<j ==> {eq_tr("proof_pre_put")}; */\n'
             f'            /*@ assert \\forall integer x; 0<=x<j ==> {fields}; */\n'
             f'            /*@ assert \\forall integer x; 0<=x<j ==> {org}; */\n'
             f'            /*@ assert \\forall integer x; j<x<n ==> {eq_out("proof_pre_put")}; */\n'
             f'            /*@ assert \\forall integer x; j<x<n ==> {eq_tr("proof_pre_put")}; */\n'
             f'            /*@ assert \\forall integer x; j<x<n ==> {fields}; */\n'
             f'            /*@ assert \\forall integer x; j<x<n ==> {org}; */\n'
             f'            /*@ assert {org.replace("[x]","[j]")}; */\n')
    body=sub(body,'    for(k = 0; k < nt; ++k) {\n        assert(',r'''    /*@ loop invariant 0<=k<=nt && keys_ok(&keys[0],0,k-1,proof_key_bound);
     loop assigns k,keys[0 .. @NT-1];
     loop variant nt-k;
     */
    for(k = 0; k < nt; ++k) {
        proof_check('''.replace('@NT',NT))
    body=sub(body,'proof_check(trials[k].cost >= 0 && trials[k].cost < (1L << 24) && trials[k].run < 8192);',
             'proof_check(trials[k].cost >= 0, trials[k].cost < (1L << 24), trials[k].run < 8192);')
    body=sub(body,'    for(j = 0; j < n; ++j)\n        out[j] = ',r'''    /*@ loop invariant 0<=j<=n && keys_ok(&keys[0],0,n-1,proof_key_bound);
     loop invariant \forall integer x; 0<=x<j ==> 0<=keys[x]%1024<nt && same_node_p(&out[x],&trials[keys[x]%1024]);
     loop assigns j,out[0 .. width-1];
     loop variant n-j;
     */
    for(j = 0; j < n; ++j)
        out[j] = ''')
    # assert() is a runtime check whose failure branch the contract makes unreachable, which WP's smoke test
    # reports as dead code; a call to a function that requires the condition proves it without that branch.
    check='/*@ requires a && b && c; assigns \\nothing; ensures a && b && c; */\nvoid proof_check(int a, int b, int c);\n'
    return CMP+cmp+check+BEAM_SELECT+body


def generate_select(source):
    return preamble(source)+NODE_MODELS+decls_sort(source)+select_text(source)


DECIDE_SRC=('static long zbm_decide_chunk_beam(','static int zbm_build_compressed_chunk_dp(')
BLOCK_START='        uint16_t candidates[255 + CRUSHLZBITMAP_MAX_BEAM_WIDTH];\n'
BLOCK_END='        if(!nt) return -1;\n'


def trials_fn(source):
    section('zbm_beam_first_seen')
    seen=fn(source,'static inline int zbm_beam_first_seen(','/* Hoare partition')
    seen=sub(seen,'    unsigned h = (uint32_t)(p * 2654435761u) >> (32 - ZBM_BEAM_SEEN_BITS);','    unsigned h = proof_seen_slot(p);')
    seen=sub(seen,'        h = (h + 1) & mask;','        h = proof_and(h + 1, mask);')
    seen=sub(seen,'    while(tab[h].stamp == stamp) {','    /*@ loop invariant h<(1<<ZBM_BEAM_SEEN_BITS); loop assigns h; */\n    while(tab[h].stamp == stamp) {')
    seen=r'''/*@ requires \valid(tab+(0 .. (1<<ZBM_BEAM_SEEN_BITS)-1));
 assigns tab[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1];
*/
'''+seen.replace('static inline int','static int',1)
    section('proof_beam_trials')
    body=fn(source,*DECIDE_SRC)
    a=body.index(BLOCK_START);b=body.index(BLOCK_END,a)
    blk=body[a:b]
    pos='state->preread+8*i'
    blk=sub(blk,'        for(j = 0; j < state->dp_ncand[i]; ++j) {',f'''        /*@ loop invariant 0<=j<=state->dp_ncand[i] && 0<=nc<=j;
         loop invariant \\forall integer x; 0<=x<nc ==> 8<=candidates[x]<={pos};
         loop assigns j,nc,candidates[0 .. 255+CRUSHLZBITMAP_MAX_BEAM_WIDTH-1],seen[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1];
         loop variant state->dp_ncand[i]-j;
         */
        for(j = 0; j < state->dp_ncand[i]; ++j) {{''')
    blk=sub(blk,'        for(j = 0; j < np; ++j) {\n            uint16_t p = prev[j].period;',f'''        /*@ loop invariant 0<=j<=np && 0<=nc<=state->dp_ncand[i]+j;
         loop invariant \\forall integer x; 0<=x<nc ==> 8<=candidates[x]<={pos};
         loop assigns j,nc,candidates[0 .. 255+CRUSHLZBITMAP_MAX_BEAM_WIDTH-1],seen[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1];
         loop variant np-j;
         */
        for(j = 0; j < np; ++j) {{
            uint16_t p = prev[j].period;''')
    blk=sub(blk,'        memset(period_keys, 0, (size_t)width * 4 * sizeof(*period_keys));','        proof_zero_pkeys(period_keys, width);')
    blk=sub(blk,'        memset(bonus, 0xff, sizeof(bonus));','        proof_fill_bonus(bonus);')
    blk=sub(blk,'& hash_mask;','proof_and_end;',4)
    blk=sub(blk,'unsigned h = ((unsigned)prev[j].period * 40503u >> 8) proof_and_end','unsigned h = proof_and((unsigned)prev[j].period * 40503u >> 8, hash_mask);')
    blk=sub(blk,'unsigned h = ((unsigned)p * 40503u >> 8) proof_and_end','unsigned h = proof_and((unsigned)p * 40503u >> 8, hash_mask);')
    blk=sub(blk,'h = (h + 1) proof_and_end','h = proof_and(h + 1, hash_mask);',2)
    blk=sub(blk,'state->bmap_num_tbl[bm | pbc << 8]','state->bmap_num_tbl[proof_bmkey(bm, pbc)]')
    blk=sub(blk,'                int *g = bonus[prev[j].key][delta];\n                if(g[0] < 0) g[0] = j;\n                else if(g[1] < 0 && prev[j].period != prev[g[0]].period) g[1] = j;',
            '                if(bonus[prev[j].key][delta][0] < 0) bonus[prev[j].key][delta][0] = j;\n'
            '                else if(bonus[prev[j].key][delta][1] < 0 && prev[j].period != prev[bonus[prev[j].key][delta][0]].period) bonus[prev[j].key][delta][1] = j;')
    blk=sub(blk,'                const int *g = bonus[key][delta];\n                options[delta + 1] = g[0] >= 0 && prev[g[0]].period != p ? g[0] : g[1];',
            '                options[delta + 1] = bonus[key][delta][0] >= 0 && prev[bonus[key][delta][0]].period != p ? bonus[key][delta][0] : bonus[key][delta][1];')
    blk=sub(blk,'        for(j = 0; j < np; ++j) {\n            unsigned h',f'''        /*@ loop invariant 0<=j<=np && 0<=base[0]<=0 && -1<=base[1]<j && hash_mask==4*width-1;
         loop invariant \\forall integer h; 0<=h<=hash_mask && period_keys[h]!=0 ==> -1<=period_heads[h]<j;
         loop invariant \\forall integer x; 0<=x<j ==> -1<=links[x]<x;
         loop invariant {BONUS_OK.replace('J','j')};
         loop assigns j,base[1],period_keys[0 .. 4*CRUSHLZBITMAP_MAX_BEAM_WIDTH-1],period_heads[0 .. 4*CRUSHLZBITMAP_MAX_BEAM_WIDTH-1],
          links[0 .. CRUSHLZBITMAP_MAX_BEAM_WIDTH-1],bonus[0 .. 15][0 .. 1][0 .. 1];
         loop variant np-j;
         */
        for(j = 0; j < np; ++j) {{
            unsigned h''')
    blk=sub(blk,'            while(period_keys[h] && period_keys[h] != prev[j].period) h',
            '            /*@ loop invariant h<=hash_mask; loop assigns h; */\n'
            '            while(period_keys[h] && period_keys[h] != prev[j].period) h')
    trial0=TRIAL_OK.replace('T.','best[0].').replace('state->preread+8*i','state->preread+8*i')
    trial1=TRIAL_OK.replace('T.','best[1].')
    blk=sub(blk,'        for(k = 0; k < nc; ++k) {',f'''        /*@ loop invariant 0<=k<=nc && 0<=nt<=2*k && 0<=base[0]<=0 && -1<=base[1]<np && hash_mask==4*width-1;
         loop invariant \\forall integer h; 0<=h<=hash_mask && period_keys[h]!=0 ==> -1<=period_heads[h]<np;
         loop invariant \\forall integer x; 0<=x<np ==> -1<=links[x]<x;
         loop invariant {BONUS_OK.replace('J','np')};
         loop invariant \\forall integer x; 0<=x<nt ==> {TRIAL_OK.replace('T.','trials[x].')};
         loop assigns k,j,nt,trials[0 .. {NT}-1];
         loop variant nc-k;
         */
        for(k = 0; k < nc; ++k) {{''')
    blk=sub(blk,'            while(period_keys[h] && period_keys[h] != p) h',
            '            /*@ loop invariant h<=hash_mask; loop assigns h; */\n'
            '            while(period_keys[h] && period_keys[h] != p) h')
    blk=sub(blk,'            if(period_keys[h]) for(j = period_heads[h]; j >= 0; j = links[j]) {',f'''            if(period_keys[h])
            /*@ loop invariant -1<=j<np && (best[0].cost<ZBM_DP_INF ==> {trial0});
             loop assigns j,best[0];
             */
            for(j = period_heads[h]; j >= 0; j = links[j]) {{''')
    blk=sub(blk,'            for(int delta = 0; delta < 2; ++delta) {',r'''            /*@ loop invariant 0<=delta<=2 && -1<=options[0]<np && (\forall integer x; 1<=x<=delta ==> -1<=options[x]<np);
             loop assigns delta,options[1 .. 2];
             loop variant 2-delta;
             */
            for(int delta = 0; delta < 2; ++delta) {''')
    blk=sub(blk,'            for(int oi = 0; oi < 3; ++oi) {',f'''            /*@ loop invariant 0<=oi<=3 && (best[1].cost<ZBM_DP_INF ==> {trial1});
             loop invariant \\forall integer x; 0<=x<3 ==> -1<=options[x]<np;
             loop assigns oi,j,best[1];
             loop variant 3-oi;
             */
            for(int oi = 0; oi < 3; ++oi) {{''')
    blk=sub(blk,'            for(j = 0; j < 2; ++j) if(best[j].cost < ZBM_DP_INF) trials[nt++] = best[j];',f'''            /*@ loop invariant 0<=j<=2 && 0<=nt<=2*k+j;
             loop invariant \\forall integer x; 0<=x<nt ==> {TRIAL_OK.replace('T.','trials[x].')};
             loop assigns j,nt,trials[0 .. {NT}-1];
             loop variant 2-j;
             */
            for(j = 0; j < 2; ++j) if(best[j].cost < ZBM_DP_INF) trials[nt++] = best[j];''')
    head=('static int proof_beam_trials(struct zbm_compress_state *state, const uint8_t *chunk_src, int i, int first, int width,\n'
          '    const struct zbm_beam_node *prev, int np, struct zbm_beam_seen *seen, struct zbm_beam_node *trials)')
    return seen+TRIALS+head+'\n{\n    int j, k;\n'+blk+'    return nt;\n}\n', head


def generate_trials(source):
    text,_=trials_fn(source)
    return preamble(source)+TRIAL_MODELS+'#define zbm_bmprot_of(b, pbc) proof_bmprot_of(b, pbc)\n'+text


ZERO_SEEN=r'''
/*@ requires \valid(d+(0 .. (1<<ZBM_BEAM_SEEN_BITS)-1)); assigns d[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1]; */
static void proof_zero_seen(struct zbm_beam_seen *d);
/*@ requires 0<=n<=CRUSHLZBITMAP_MAX_BEAM_WIDTH && \valid(d+(0 .. n-1)) && \valid_read(s+(0 .. n-1));
 requires \separated(d+(0 .. n-1),s+(0 .. n-1));
 assigns d[0 .. n-1];
 ensures \forall integer j; 0<=j<n ==> same_node(d[j],\old(s[j]));
*/
static void proof_copy_nodes(struct zbm_beam_node *d, const struct zbm_beam_node *s, int n);
'''

SHAPE=dp.SHAPE

BEAM_REQ=r'''
 requires \valid(state);
 GEOM
 requires 1<=state->params.p.beam.beam_width<=CRUSHLZBITMAP_MAX_BEAM_WIDTH;
 requires 1<=state->dp_cand_stride<=255 && \valid_read(CAND) && cands_ok(state);
 requires \valid(TRACE) && \valid(SEEN);
 requires \separated(TRACE,SEEN,CAND,state,BUF);
 requires proof_table_ok(&state->bmap_num_tbl[0]);
'''.replace('GEOM',GEOM.strip()).replace('CAND',CAND).replace('TRACE',TRACE).replace('SEEN',SEEN).replace('BUF',BUF)

DECIDE=r'''
/*@ BEAM_REQ
 requires FIRST<state->dp_nblocks<=ZBM_MAX_BITMAP_COUNT && 8*state->dp_nblocks-7<=state->decmp_len<=8*state->dp_nblocks;
 assigns state->src,state->read,state->period,state->bmp_cnt,state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1],
  state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],
  state->dp_chosen[0 .. ZBM_MAX_BITMAP_COUNT-1],state->beam_seen[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1],
  state->beam_trace[0 .. ZBM_MAX_BITMAP_COUNT*state->params.p.beam.beam_width-1];
 ensures \result==-1 || 0<=\result;
 ensures \result>=0 ==> state->read==state->decmp_len && state->src==chunk_src+state->decmp_len;
 ensures \result>=0 ==> 8*state->bmp_cnt-7<=state->decmp_len<=8*state->bmp_cnt;
 ensures \result>=0 ==> SHAPE && \result<=8*state->bmp_cnt;
 ensures \result<0 ==> state->read==\old(state->read) && state->src==\old(state->src);
*/
'''.replace('BEAM_REQ',BEAM_REQ.strip()).replace('FIRST',FIRST).replace('SHAPE',SHAPE)


def decide_text(source,head):
    section('zbm_decide_chunk_beam')
    body=fn(source,*DECIDE_SRC)
    a=body.index(BLOCK_START);b=body.index(BLOCK_END,a)
    body=body[:a]+'        int nt = proof_beam_trials(state, chunk_src, i, first, width, prev, np, seen, trials);\n'+body[b:]
    body=sub(body,'    memset(seen, 0, sizeof(*seen) << ZBM_BEAM_SEEN_BITS);','    proof_zero_seen(seen);')
    body=sub(body,'    memset(state->usecnts, 0, sizeof(state->usecnts));','    proof_zero_usecnts(state->usecnts);')
    body=sub(body,'        memcpy(prev, next, (size_t)np * sizeof(prev[0]));','        proof_copy_nodes(prev, next, np);')
    body=sub(body,'    long literals = 0;\n','    long literals = 0;\n    /*@ ghost int proof_np[ZBM_MAX_BITMAP_COUNT]; */\n    /*@ ghost int proof_rb[ZBM_MAX_BITMAP_COUNT]; */\n')
    body=sub(body,'        np = zbm_beam_select(trials, nt, width, next);\n',
             '        np = zbm_beam_select(trials, nt, width, next);\n'
             '        /*@ assert \\forall integer q; 0 <= q < np ==>\n'
             '              8 <= next[q].period <= state->preread + 8 * i &&\n'
             '              0 <= next[q].cost <= 92 * (i - first + 1) &&\n'
             '              next[q].parent < (i == first ? 1 : proof_np[i - 1]) &&\n'
             '              next[q].key <= 14 && 1 <= next[q].run <= i + 1; */\n'
             '        /*@ ghost int proof_row = i * width; */\n'
             '        /*@ assert 0 <= proof_row && proof_row + width <= ZBM_MAX_BITMAP_COUNT * width; */\n'
             '        /*@ ghost proof_trace_sep(first, i, width, proof_rb, proof_np); */\n'
             '        /*@ ghost proof_np[i] = np; */\n'
             '        /*@ ghost proof_rb[i] = proof_row; */\n'
             '        /*@ ghost proof_pre_j: ; */\n'
             '        /*@ assert (integer)((size_t)i * (size_t)width) == proof_row; */\n')
    W='state->params.p.beam.beam_width'
    rows=(r'''L3_np: \forall integer r; first<=r<i ==> 1<=proof_np[r]<=width;
     loop invariant L3_rb: \forall integer r; first<=r<i ==> proof_rb[r]==r*width && 0<=proof_rb[r] && proof_rb[r]+width<=ZBM_MAX_BITMAP_COUNT*width;
     loop invariant L3_p0: \forall integer r, idx; first<=r<i && proof_rb[r]<=idx<proof_rb[r]+proof_np[r] ==> 8<=trace[idx].period;
     loop invariant L3_p1: \forall integer r, idx; first<=r<i && proof_rb[r]<=idx<proof_rb[r]+proof_np[r] ==> trace[idx].period<=state->preread+8*r;
     loop invariant L3_par0: \forall integer r, idx; first<=r<i && r==first && proof_rb[r]<=idx<proof_rb[r]+proof_np[r] ==> trace[idx].parent<1;
     loop invariant L3_par1: \forall integer r, idx; first<r<i && proof_rb[r]<=idx<proof_rb[r]+proof_np[r] ==> trace[idx].parent<proof_np[r-1]''')
    body=sub(body,'    for(i = first; i < nb; ++i) {\n        int nt',f'''    /*@ loop invariant first<=i<=nb && 1<=np<=width && np==(i==first ? 1 : proof_np[i-1]);
     loop invariant {PREV_OK};
     loop invariant {rows};
     loop assigns i,j,np,prev[0 .. CRUSHLZBITMAP_MAX_BEAM_WIDTH-1],next[0 .. CRUSHLZBITMAP_MAX_BEAM_WIDTH-1],
      trials[0 .. {NT}-1],seen[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1],trace[0 .. ZBM_MAX_BITMAP_COUNT*width-1],proof_np[first .. nb-1],proof_rb[first .. nb-1];
     loop variant nb-i;
     */
    for(i = first; i < nb; ++i) {{
        int nt''')
    body=sub(body,'        for(j = 0; j < np; ++j) {\n            trace[(size_t)i * width + j] = (struct zbm_beam_trace){next[j].period, next[j].parent};\n        }',
             '        proof_store_trace_row(trace + (size_t)i * width, width, np, next);')
    body=sub(body,'        proof_copy_nodes(prev, next, np);',
             '        /*@ assert \\forall integer q; 0 <= q < np ==> trace[proof_row + q].period == next[q].period; */\n'
             '        /*@ assert \\forall integer q; 0 <= q < np ==> trace[proof_row + q].parent == next[q].parent; */\n'
             '        /*@ ghost\n'
             '          int pq = 0;\n'
             '          /@ loop invariant 0 <= pq <= np;\n'
             '             loop invariant \\forall integer idx; proof_rb[i] <= idx < proof_rb[i] + pq ==>\n'
             '               8 <= trace[idx].period && trace[idx].period <= state->preread + 8 * i &&\n'
             '               trace[idx].parent < (i == first ? 1 : proof_np[i - 1]);\n'
             '             loop assigns pq;\n'
             '             loop variant np - pq;\n'
             '          @/\n'
             '          while (pq < np) {\n'
             '            /@ assert proof_rb[i] + pq == proof_row + pq; @/\n'
             '            /@ assert 8 <= next[pq].period <= state->preread + 8 * i && next[pq].parent < (i == first ? 1 : proof_np[i - 1]); @/\n'
             '            /@ assert 8 <= trace[proof_rb[i] + pq].period && trace[proof_rb[i] + pq].period <= state->preread + 8 * i && trace[proof_rb[i] + pq].parent < (i == first ? 1 : proof_np[i - 1]); @/\n'
             '            ++pq;\n'
             '          }\n'
             '        */\n'
             '        /*@ assert \\forall integer a; 0 <= a < proof_row ==> trace[a].period == \\at(trace[a].period, proof_pre_j) && trace[a].parent == \\at(trace[a].parent, proof_pre_j); */\n'
             '        /*@ assert \\forall integer r; first <= r < i ==> 0 <= proof_rb[r] && proof_rb[r] + proof_np[r] <= proof_row; */\n'
             '        /*@ assert \\forall integer r, idx; first <= r < i && proof_rb[r] <= idx < proof_rb[r] + proof_np[r] ==> 0 <= idx < proof_row; */\n'
             '        /*@ assert \\forall integer r, idx; first <= r < i && proof_rb[r] <= idx < proof_rb[r] + proof_np[r] ==> 8 <= trace[idx].period; */\n'
             '        /*@ assert \\forall integer r, idx; first <= r < i && proof_rb[r] <= idx < proof_rb[r] + proof_np[r] ==> trace[idx].period <= state->preread + 8 * r; */\n'
             '        /*@ assert \\forall integer r, idx; first <= r < i && r == first && proof_rb[r] <= idx < proof_rb[r] + proof_np[r] ==> trace[idx].parent < 1; */\n'
             '        /*@ assert \\forall integer r, idx; first < r < i && proof_rb[r] <= idx < proof_rb[r] + proof_np[r] ==> trace[idx].parent < proof_np[r - 1]; */\n'
             '        /*@ assert \\forall integer idx; proof_rb[i] <= idx < proof_rb[i] + proof_np[i] ==> (i == first ==> trace[idx].parent < 1) && (first < i ==> trace[idx].parent < proof_np[i - 1]); */\n'
             '        /*@ assert L3_par1_step: \\forall integer r, idx; first < r <= i && proof_rb[r] <= idx < proof_rb[r] + proof_np[r] ==> trace[idx].parent < proof_np[r - 1]; */\n'
             '        proof_copy_nodes(prev, next, np);')
    body=sub(body,'    for(i = nb - 1; i >= first; --i) {',r'''    /*@ loop invariant first-1<=i<=nb-1 && (i>=first ==> 0<=j<proof_np[i]);
     loop invariant \forall integer r; i<r<nb ==> 8<=state->dp_chosen[r]<=state->preread+8*r;
     loop assigns i,j,state->dp_chosen[first .. nb-1];
     loop variant i-first+1;
     */
    for(i = nb - 1; i >= first; --i) {
        /*@ assert (integer)((size_t)i * (size_t)width + (size_t)j) == proof_rb[i] + j; */''')
    body=sub(body,'    for(i = first; i < nb; ++i) {\n        uint16_t p',f'''    /*@ loop invariant first<=i<=nb && state->bmp_cnt==i;
     loop invariant i<nb ==> state->read==8*i;
     loop invariant i==nb ==> state->read==state->decmp_len;
     loop invariant state->src==chunk_src+state->read;
     loop invariant 0<=literals<=8*i;
     loop invariant {SHAPE};
     loop assigns i,literals,state->src,state->read,state->period,state->bmp_cnt,
      state->bitmaps[0 .. ZBM_MAX_BITMAP_COUNT-1],state->periods[0 .. ZBM_MAX_BITMAP_COUNT-1],state->usecnts[0 .. ZBM_POSSIBLE_BMPROTS-1];
     loop variant nb-i;
     */
    for(i = first; i < nb; ++i) {{
        uint16_t p''')
    body=sub(body,'    return literals;\n',
             '    /*@ assert state->read == state->decmp_len && state->src == chunk_src + state->decmp_len; */\n'
             '    return literals;\n')
    return body


STORE_TRACE_ROW=r'''
/*@ ghost
  /@ requires 0<=first<=i<ZBM_MAX_BITMAP_COUNT && 1<=width<=CRUSHLZBITMAP_MAX_BEAM_WIDTH;
     requires \valid_read(rb+(first .. ZBM_MAX_BITMAP_COUNT-1)) && \valid_read(npa+(first .. ZBM_MAX_BITMAP_COUNT-1));
     requires \forall integer r; first<=r<i ==> 1<=npa[r]<=width && rb[r]==r*width;
     assigns \nothing;
     ensures (integer)((size_t)i * (size_t)width) == i * width;
     ensures \forall integer r; first<=r<i ==> 0<=rb[r] && rb[r]+npa[r]<=i*width;
  @/
  static void proof_trace_sep(int first, int i, int width, const int \ghost *rb, const int \ghost *npa)
  {
      int pr = i;
      int pbase = i * width;
      /@ loop invariant first<=pr<=i && pbase==pr*width && pbase<=i*width;
         loop invariant \forall integer r; pr<=r<i ==> 0<=rb[r] && rb[r]+npa[r]<=i*width;
         loop assigns pr, pbase;
         loop variant pr-first;
      @/
      while(pr > first) {
          --pr;
          pbase -= width;
          /@ assert rb[pr] == pr * width && 1 <= npa[pr] <= width; @/
          /@ assert 0 <= pbase && pbase + width <= i * width; @/
          /@ assert 0 <= rb[pr] && rb[pr] + npa[pr] <= i * width; @/
      }
  }
*/

/*@ requires 1<=width<=CRUSHLZBITMAP_MAX_BEAM_WIDTH && 1<=np<=width;
 requires \valid(row+(0 .. width-1)) && \valid_read(next+(0 .. np-1));
 requires \separated(row+(0 .. width-1),next+(0 .. np-1));
 assigns row[0 .. width-1];
 ensures \forall integer q; 0<=q<np ==> row[q].period==\old(next[q].period) && row[q].parent==\old(next[q].parent);
*/
static void proof_store_trace_row(struct zbm_beam_trace *row, int width, int np, const struct zbm_beam_node *next)
{
    int j;
    /*@ loop invariant 0<=j<=np;
     loop invariant \forall integer q; 0<=q<j ==> row[q].period==next[q].period && row[q].parent==next[q].parent;
     loop assigns j,row[0 .. width-1];
     loop variant np-j;
    */
    for(j = 0; j < np; ++j) {
        row[j].period = next[j].period;
        row[j].parent = next[j].parent;
    }
}
'''


def generate_decide(source):
    _,head=trials_fn(source)
    g=preamble(source)+row_chunk.PREPARE+ZERO_SEEN
    g+=dp.append_decl(source)
    g+=BEAM_SELECT+'static int zbm_beam_select(const struct zbm_beam_node *trials, int nt, int width, struct zbm_beam_node *out);\n'
    g+=STORE_TRACE_ROW
    g+=TRIALS+head+';\n'
    g+=DECIDE+decide_text(source,head)
    return g


TRACE_RANGE='state->beam_trace[0 .. ZBM_MAX_BITMAP_COUNT*state->params.p.beam.beam_width-1]'
SEEN_RANGE='state->beam_seen[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1]'

BREQ=r"""
 ROW_REQ
 requires state->row_tab2!=\null && 1<=state->dp_cand_stride<=255 && \valid(CAND) && \separated(CAND,state,BUF,TAB2);
 requires 1<=state->params.p.beam.beam_width<=CRUSHLZBITMAP_MAX_BEAM_WIDTH;
 requires \valid(TRACE) && \valid(SEEN) && \separated(TRACE,SEEN,CAND,state,BUF,TAB2);
""".replace('ROW_REQ',row_chunk.ROW_REQ.replace('chunk_src','state->src').strip()).replace('CAND',CAND) \
   .replace('TRACE',TRACE).replace('SEEN',SEEN).replace('TAB2',TAB2).replace('BUF',BUF)


def builder_text(source):
    section('zbm_build_compressed_chunk_beam')
    a=source.index('static int zbm_build_compressed_chunk_beam(')
    body=source[a:source.index('static int zbm_compress_single_chunk(',a)]
    body=sub(body,'    hdr = (struct zbm_cmp_chunk_hdr *)state->dest;','    hdr = proof_hdr_at(state->dest);')
    body=sub(body,'    memset(state->is_top_estimate, 0, sizeof(state->is_top_estimate));','    proof_zero_top(state->is_top_estimate);')
    body=sub(body,'    memset(state->dp_ncand, 0, sizeof(state->dp_ncand));','    proof_zero_ncand(state->dp_ncand);')
    body=sub(body,'    int err;\n','    int err;\n    unsigned proof_prefix[ZBM_MAX_BITMAP_COUNT + 1];\n')
    body=sub(body,'    data_bytes = zbm_decide_chunk_row(state, chunk_src);',
             '    data_bytes = zbm_decide_chunk_row(state, chunk_src, proof_prefix);\n'
             '    /*@ assert data_bytes < 0 || (cands_ok(state) && live_counts(&state->usecnts[0])); */')
    body=sub(body,'    zbm_snapshot_save(state, &state->best);',
             '    /*@ assert \\separated(state->dp_cand + (0 .. ZBM_MAX_BITMAP_COUNT * state->dp_cand_stride - 1), state); */\n'
             '    /*@ assert cands_ok(state); */\n'
             '    /*@ ghost proof_unfold_cands_ok(state); */\n'
             '    /*@ assert \\forall integer k; 0 <= k < ZBM_POSSIBLE_BMPROTS && k % 4 == 3 ==> state->usecnts[k] == 0; */\n'
             '    /*@ ghost proof_pre_save0: ; */\n'
             '    zbm_snapshot_save(state, &state->best);\n'
             '    /*@ assert \\separated(state->usecnts + (0 .. ZBM_POSSIBLE_BMPROTS - 1), &state->best); */\n'
             '    /*@ assert \\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->usecnts[q] == \\at(state->usecnts[q], proof_pre_save0); */\n'
             '    /*@ assert \\forall integer k; 0 <= k < ZBM_POSSIBLE_BMPROTS && k % 4 == 3 ==> state->usecnts[k] == 0; */\n'
             '    /*@ assert state->dp_cand == \\at(state->dp_cand, proof_pre_save0) &&\n'
             '          state->dp_cand_stride == \\at(state->dp_cand_stride, proof_pre_save0) &&\n'
             '          state->preread == \\at(state->preread, proof_pre_save0) &&\n'
             '          (\\forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> state->dp_ncand[b] == \\at(state->dp_ncand[b], proof_pre_save0)) &&\n'
             '          (\\forall integer k; 0 <= k < ZBM_MAX_BITMAP_COUNT * state->dp_cand_stride ==> state->dp_cand[k] == \\at(state->dp_cand[k], proof_pre_save0)); */\n'
             '    /*@ ghost proof_live_counts(&state->usecnts[0]); */\n'
             '    /*@ assert B_s1: \\forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> 0 <= state->dp_ncand[b] <= state->dp_cand_stride; */\n'
             '    /*@ ghost proof_stride_bound(state); */\n'
             '    /*@ assert B_s3: \\forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * state->dp_cand_stride <= k < b * state->dp_cand_stride + state->dp_ncand[b] ==> state->dp_cand[k] == \\at(state->dp_cand[k], proof_pre_save0); */\n'
             '    /*@ assert B_s4: \\forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * state->dp_cand_stride <= k < b * state->dp_cand_stride + state->dp_ncand[b] ==> 8 <= state->dp_cand[k] <= state->preread + 8 * b; */\n'
             '    /*@ ghost proof_fold_cands_ok(state); */\n'
             '    /*@ assert B_cands1: cands_ok(state); */')
    body=sub(body,'    state->best_size = zbm_score_trial(state, data_bytes);',
             '    /*@ assert \\separated(state->dp_ncand + (0 .. ZBM_MAX_BITMAP_COUNT - 1), state->meta_scratch + (0 .. ZBM_META_SCRATCH_SIZE - 1), state->bmap_num_tbl + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->is_top_estimate + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->top_bitmaps + (0 .. ZBM_BITMAP_COUNT - 1), state->usecnts + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->bmap_nums + (0 .. ZBM_MAX_BITMAP_COUNT + 15), state->run_bnd + (0 .. 64), state->run_long + (0 .. 64), &state->written, &state->dest, &state->dest_end); */\n'
             '    /*@ assert \\separated(state->dp_cand + (0 .. ZBM_MAX_BITMAP_COUNT * state->dp_cand_stride - 1), state); */\n'
             '    /*@ assert 0 <= state->best.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '          (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt <= 2) &&\n'
             '          (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] <= state->best.bmp_cnt) &&\n'
             '          (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> state->best.usecnts[q] == 0); */\n'
             '    /*@ ghost proof_pre_score0: ; */\n'
             '    state->best_size = zbm_score_trial(state, data_bytes);\n'
             '    /*@ assert state->read <= state->decmp_len && state->src == \\at(state->src, Pre) + state->read; */')
    body=sub(body,'    /* The beam all but never rescues',
             '    /*@ assert state->best.bmp_cnt == \\at(state->best.bmp_cnt, proof_pre_score0) &&\n'
             '          (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt == \\at(state->best.bitmaps[q].period_bytecnt, proof_pre_score0)) &&\n'
             '          (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] == \\at(state->best.usecnts[q], proof_pre_score0)); */\n'
             '    /*@ assert 0 <= state->best.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '          (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt <= 2) &&\n'
             '          (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] <= state->best.bmp_cnt) &&\n'
             '          (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> state->best.usecnts[q] == 0); */\n'
             '    /*@ assert state->read <= state->decmp_len && state->src == \\at(state->src, Pre) + state->read; */\n'
             '    /*@ ghost proof_pre_beam: ; */\n'
             '    /* The beam all but never rescues')
    body=sub(body,'        data_bytes = zbm_decide_chunk_beam(state, chunk_src);',
             '        /*@ assert state->dp_cand == \\at(state->dp_cand, proof_pre_score0) &&\n'
             '              state->dp_cand_stride == \\at(state->dp_cand_stride, proof_pre_score0) &&\n'
             '              state->preread == \\at(state->preread, proof_pre_score0) &&\n'
             '              (\\forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> state->dp_ncand[b] == \\at(state->dp_ncand[b], proof_pre_score0)) &&\n'
             '              (\\forall integer k; 0 <= k < ZBM_MAX_BITMAP_COUNT * state->dp_cand_stride ==> state->dp_cand[k] == \\at(state->dp_cand[k], proof_pre_score0)); */\n'
             '        /*@ assert B_t1: \\forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> 0 <= state->dp_ncand[b] <= state->dp_cand_stride; */\n'
             '        /*@ ghost proof_stride_bound(state); */\n'
             '        /*@ assert B_t3: \\forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * state->dp_cand_stride <= k < b * state->dp_cand_stride + state->dp_ncand[b] ==> state->dp_cand[k] == \\at(state->dp_cand[k], proof_pre_score0); */\n'
             '        /*@ assert B_t4: \\forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * state->dp_cand_stride <= k < b * state->dp_cand_stride + state->dp_ncand[b] ==> 8 <= state->dp_cand[k] <= state->preread + 8 * b; */\n'
             '        /*@ ghost proof_fold_cands_ok(state); */\n'
             '        /*@ assert B_cands2: cands_ok(state); */\n'
             '        data_bytes = zbm_decide_chunk_beam(state, chunk_src);\n'
             '        /*@ assert B_read_beam: state->read <= state->decmp_len && state->src == \\at(state->src, Pre) + state->read; */\n'
             '        /*@ assert state->best.bmp_cnt == \\at(state->best.bmp_cnt, proof_pre_beam) &&\n'
             '              (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt == \\at(state->best.bitmaps[q].period_bytecnt, proof_pre_beam)) &&\n'
             '              (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] == \\at(state->best.usecnts[q], proof_pre_beam)); */\n'
             '        /*@ assert B_best: 0 <= state->best.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '              (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt <= 2) &&\n'
             '              (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] <= state->best.bmp_cnt) &&\n'
             '              (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> state->best.usecnts[q] == 0); */')
    body=sub(body,'            total = zbm_score_trial(state, data_bytes);',
             '            /*@ assert live_counts(&state->usecnts[0]); */\n'
             '            /*@ assert 0 <= candidate.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '                  (\\forall integer q; 0 <= q < candidate.bmp_cnt ==> candidate.bitmaps[q].period_bytecnt <= 2) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> candidate.usecnts[q] <= candidate.bmp_cnt) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> candidate.usecnts[q] == 0); */\n'
             '            /*@ assert B_cand_best: state->best.bmp_cnt == \\at(state->best.bmp_cnt, proof_pre_beam) &&\n'
             '                  (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt == \\at(state->best.bitmaps[q].period_bytecnt, proof_pre_beam)) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] == \\at(state->best.usecnts[q], proof_pre_beam)); */\n'
             '            /*@ assert B_cand_best_ok: 0 <= state->best.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '                  (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt <= 2) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] <= state->best.bmp_cnt) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> state->best.usecnts[q] == 0); */\n'
             '            /*@ assert \\separated(&state->best, state->meta_scratch + (0 .. ZBM_META_SCRATCH_SIZE - 1), state->top_bitmaps + (0 .. ZBM_BITMAP_COUNT - 1), state->usecnts + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->bmap_num_tbl + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->bmap_nums + (0 .. ZBM_MAX_BITMAP_COUNT + 15), state->run_bnd + (0 .. 64), state->run_long + (0 .. 64), state->is_top_estimate + (0 .. ZBM_POSSIBLE_BMPROTS - 1), &state->written, &state->dest, &state->dest_end); */\n'
             '            /*@ assert \\separated(state->best.bitmaps + (0 .. ZBM_MAX_BITMAP_COUNT - 1), state->meta_scratch + (0 .. ZBM_META_SCRATCH_SIZE - 1), state->top_bitmaps + (0 .. ZBM_BITMAP_COUNT - 1), state->bmap_num_tbl + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->bmap_nums + (0 .. ZBM_MAX_BITMAP_COUNT + 15), state->is_top_estimate + (0 .. ZBM_POSSIBLE_BMPROTS - 1)); */\n'
             '            /*@ assert B_sep_bu: \\separated(state->best.usecnts + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->usecnts + (0 .. ZBM_POSSIBLE_BMPROTS - 1), state->bmap_nums + (0 .. ZBM_MAX_BITMAP_COUNT + 15), state->run_bnd + (0 .. 64), state->run_long + (0 .. 64)); */\n'
             '            /*@ ghost proof_pre_score1: ; */\n'
             '            total = zbm_score_trial(state, data_bytes);')
    body=sub(body,'            if(total && total < state->best_size) {',
             '            /*@ assert B_best2: state->best.bmp_cnt == \\at(state->best.bmp_cnt, proof_pre_score1) &&\n'
             '                  (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt == \\at(state->best.bitmaps[q].period_bytecnt, proof_pre_score1)) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] == \\at(state->best.usecnts[q], proof_pre_score1)); */\n'
             '            /*@ assert B_best2_ok: 0 <= state->best.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '                  (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt <= 2) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] <= state->best.bmp_cnt) &&\n'
             '                  (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> state->best.usecnts[q] == 0); */\n'
             '            if(total && total < state->best_size) {')
    body=sub(body,'                state->best = candidate;',
             '                proof_copy_snap(&state->best, &candidate);\n'
             '                /*@ assert 0 <= state->best.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '                      (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt <= 2) &&\n'
             '                      (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] <= state->best.bmp_cnt) &&\n'
             '                      (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> state->best.usecnts[q] == 0); */')
    body=sub(body,'    zbm_snapshot_restore(state, &state->best);',
             '    /*@ assert 0 <= state->best.bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '          (\\forall integer q; 0 <= q < state->best.bmp_cnt ==> state->best.bitmaps[q].period_bytecnt <= 2) &&\n'
             '          (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS ==> state->best.usecnts[q] <= state->best.bmp_cnt) &&\n'
             '          (\\forall integer q; 0 <= q < ZBM_POSSIBLE_BMPROTS && q % 4 == 3 ==> state->best.usecnts[q] == 0); */\n'
             '    /*@ assert state->decmp_len == \\at(state->decmp_len, Pre) && state->dest_end == \\at(state->dest_end, Pre) &&\n'
             '          \\base_addr(state->dest) == \\base_addr(\\at(state->dest, Pre)) &&\n'
             '          state->dest - \\at(state->dest, Pre) == state->written - \\at(state->written, Pre) &&\n'
             '          state->dp_recording == 0 &&\n'
             '          state->buf_base == \\at(state->buf_base, Pre) && state->buf_len == \\at(state->buf_len, Pre) &&\n'
             '          state->preread == \\at(state->preread, Pre); */\n'
             '    zbm_snapshot_restore(state, &state->best);')
    body=sub(body,'    err = zbm_emit_literals(state, chunk_src, -1);',
             '    /*@ assert \\separated(state, state->dest + (0 .. state->dest_end - state->dest - 1)); */\n'
             '    /*@ assert \\forall integer k; 0 <= k < ZBM_POSSIBLE_BMPROTS && k % 4 == 3 ==> state->usecnts[k] == 0; */\n'
             '    /*@ ghost proof_live_counts(&state->usecnts[0]); */\n'
             '    /*@ assert B_pref: 0 <= state->bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '          (\\forall integer q; 0 <= q < state->bmp_cnt ==> state->bitmaps[q].period_bytecnt <= 2) &&\n'
             '          live_counts(&state->usecnts[0]); */\n'
             '    /*@ assert B_src: state->src_end == chunk_src + state->decmp_len &&\n'
             '          state->decmp_len == \\at(state->decmp_len, Pre) && state->dest_end == \\at(state->dest_end, Pre) &&\n'
             '          state->dest - \\at(state->dest, Pre) == state->written - \\at(state->written, Pre) &&\n'
             '          state->read <= state->decmp_len && state->src == \\at(state->src, Pre) + state->read; */\n'
             '    /*@ ghost proof_pre_prefix: ; */\n'
             '    proof_literal_prefix(state->bitmaps, state->bmp_cnt, proof_prefix);\n'
             '    /*@ assert B_pref2: state->bmp_cnt == \\at(state->bmp_cnt, proof_pre_prefix) &&\n'
             '          (\\forall integer q; 0 <= q < state->bmp_cnt ==> state->bitmaps[q].period_bytecnt == \\at(state->bitmaps[q].period_bytecnt, proof_pre_prefix)); */\n'
             '    /*@ ghost proof_pre_emit: ; */\n'
             '    err = zbm_emit_literals(state, chunk_src, -1, proof_prefix);\n'
             '    /*@ assert err != 0 || (state->src == state->src_end && state->read == state->decmp_len); */\n'
             '    /*@ assert err != 0 || (state->read == state->decmp_len && state->src == \\at(state->src, Pre) + state->read); */\n'
             '    /*@ assert \\forall integer k; 0 <= k < ZBM_POSSIBLE_BMPROTS && k % 4 == 3 ==> state->usecnts[k] == 0; */\n'
             '    /*@ ghost proof_live_counts(&state->usecnts[0]); */\n'
             '    /*@ assert 0 <= state->bmp_cnt <= ZBM_MAX_BITMAP_COUNT &&\n'
             '          (\\forall integer q; 0 <= q < state->bmp_cnt ==> state->bitmaps[q].period_bytecnt <= 2) &&\n'
             '          live_counts(&state->usecnts[0]); */')
    body=sub(body,'    if(err) return err;\n    err = zbm_build_metadata(state, hdr);',
             '    if(err) return err;\n    err = zbm_build_metadata(state, hdr);\n'
             '    /*@ assert state->read == state->decmp_len && state->src == \\at(state->src, Pre) + state->read; */')
    return body


def generate_builder(source,mutant=None):
    if mutant:
        a=source.index('static int zbm_build_compressed_chunk_beam(')
        i=source.index(mutant[0],a)
        source=source[:i]+mutant[1]+source[i+len(mutant[0]):]
    g=preamble(source)+row_chunk.LIT+row_chunk.PREPARE+row_chunk.HDR_MODEL+dp.ZERO
    g+=row_chunk.DECIDE.replace('NCAND_RANGE',row_chunk.NCAND_RANGE)
    g+='static long zbm_decide_chunk_row(struct zbm_compress_state *state, const uint8_t *chunk_src, unsigned *prefix);\n'
    g+=DECIDE+'static long zbm_decide_chunk_beam(struct zbm_compress_state *state, const uint8_t *chunk_src);\n'
    sv=snapshot_values.generate(source)
    g+=dp.decl_of(sv,'static void zbm_snapshot_save(')+dp.decl_of(sv,'static void zbm_snapshot_restore(')
    g+=dp.decl_of(score_trial.generate(source),'static size_t zbm_score_trial(')
    g+='static const uint8_t zbm_pack_row[256][16];\n'
    g+=row_chunk.contract_of(literal_writer.generate(source),'static int zbm_emit_literals(')
    g+=row_chunk.contract_of(build_metadata.generate(source),'static int zbm_build_metadata(')
    g+='#define ZBM_BUILDER_ENSURES(s)\n'
    _dp_b=dp.generate_builder(source)
    _cs=_dp_b.rindex('/*@ requires \\valid(dst)',0,_dp_b.index('static void proof_copy_snap('))
    _ce=_dp_b.index('\n}\n',_cs)+3
    g+=_dp_b[_cs:_ce]
    g+=r'''
/*@ ghost
  /@ requires \valid_read(c + (0 .. ZBM_POSSIBLE_BMPROTS - 1));
     requires \forall integer k; 0 <= k < ZBM_POSSIBLE_BMPROTS && k % 4 == 3 ==> c[k] == 0;
     assigns \nothing;
     ensures live_counts(c);
  @/
  void proof_live_counts(zbm_usecnt_t *c) { }
  /@ requires \valid_read(s) && 1 <= s->dp_cand_stride <= 255;
     requires \forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> s->dp_ncand[b] <= s->dp_cand_stride;
     assigns \nothing;
     ensures \forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> 0 <= b * s->dp_cand_stride && b * s->dp_cand_stride + s->dp_ncand[b] <= ZBM_MAX_BITMAP_COUNT * s->dp_cand_stride;
  @/
  static void proof_stride_bound(const struct zbm_compress_state *s)
  {
      int stride = s->dp_cand_stride;
      int b = 0;
      /@ loop invariant 0 <= b <= ZBM_MAX_BITMAP_COUNT;
         loop invariant \forall integer r; 0 <= r < b ==> 0 <= r * stride && r * stride + s->dp_ncand[r] <= ZBM_MAX_BITMAP_COUNT * stride;
         loop assigns b;
         loop variant ZBM_MAX_BITMAP_COUNT - b;
      @/
      while (b < ZBM_MAX_BITMAP_COUNT) {
          /@ assert 0 <= b * stride && b * stride + s->dp_ncand[b] <= ZBM_MAX_BITMAP_COUNT * stride; @/
          ++b;
      }
  }
  /@ requires \valid_read(s) && cands_ok(s);
     assigns \nothing;
     ensures \forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> s->dp_ncand[b] <= s->dp_cand_stride;
     ensures \forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * s->dp_cand_stride <= k < b * s->dp_cand_stride + s->dp_ncand[b] ==>
       8 <= s->dp_cand[k] <= s->preread + 8 * b;
  @/
  static void proof_unfold_cands_ok(const struct zbm_compress_state *s) { }
  /@ requires \valid_read(s);
     requires \forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> s->dp_ncand[b] <= s->dp_cand_stride;
     requires \forall integer k, b; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * s->dp_cand_stride <= k < b * s->dp_cand_stride + s->dp_ncand[b] ==>
       8 <= s->dp_cand[k] <= s->preread + 8 * b;
     assigns \nothing;
     ensures cands_ok(s);
  @/
  static void proof_fold_cands_ok(const struct zbm_compress_state *s) { }
*/
/*@ lemma cands_range_step:
      \forall integer b, s, k;
        0 <= b < ZBM_MAX_BITMAP_COUNT && 1 <= s && b * s <= k < b * s + s ==>
        0 <= k < ZBM_MAX_BITMAP_COUNT * s;
*/
/*@ lemma cands_ok_frame{A,B}:
      \forall struct zbm_compress_state *s;
        cands_ok{A}(s) &&
        \at(s->dp_cand, A) == \at(s->dp_cand, B) &&
        \at(s->dp_cand_stride, A) == \at(s->dp_cand_stride, B) &&
        \at(s->preread, A) == \at(s->preread, B) &&
        (\forall integer b; 0 <= b < ZBM_MAX_BITMAP_COUNT ==> \at(s->dp_ncand[b], A) == \at(s->dp_ncand[b], B)) &&
        (\forall integer b, k; 0 <= b < ZBM_MAX_BITMAP_COUNT && b * \at(s->dp_cand_stride, A) <= k < b * \at(s->dp_cand_stride, A) + \at(s->dp_ncand[b], A) ==> \at(s->dp_cand[k], A) == \at(s->dp_cand[k], B)) ==>
        cands_ok{B}(s);
*/
'''
    b=dp.BUILDER.replace(',CAND_RANGE,PARENT_RANGE;',',CAND_RANGE,TRACE_RANGE,SEEN_RANGE;')
    b=sub(b,' ensures \\result==0 || \\result==ZBM_CANT_COMPRESS;',' ensures \\result==0 || \\result==ZBM_CANT_COMPRESS || \\result==ZBM_INVAL;')
    g+=b.replace('@SCRATCH',dp.SCRATCH).replace('BREQ',BREQ.strip()).replace('OUT',dp.OUT).replace('HDR',dp.HDR).replace('BUF',BUF) \
        .replace('BOUND',row_chunk.BOUND).replace('TAB2_RANGE',row_chunk.TAB2_RANGE).replace('CAND_RANGE',dp.CAND_RANGE) \
        .replace('TRACE_RANGE',TRACE_RANGE).replace('SEEN_RANGE',SEEN_RANGE)+builder_text(source)
    return g


BUILDER_MUTANTS=[
    ('beam_builder_no_block_check','    if(state->dp_nblocks > 1 &&\n','    if(\n'),
    ('beam_builder_no_score_check','    if(!state->best_size) return ZBM_CANT_COMPRESS;\n',''),
]


MUTANTS=[
    ('beam_sort_no_stack_guard','beam_sort','        while(hi - lo > 16 && sp <= 60) {','        while(hi - lo > 16) {'),
    ('beam_trials_no_key_check','beam_trials','            if(prev[j].key < 16) {','            {'),
    ('beam_decide_no_empty_check','beam_decide','        if(!nt) return -1;\n',''),
]


def declared_rewrites(name):
    """Rewrites for the shipping functions a target edits, from the recorded edits."""
    def rw(fn_,reason,**kw):
        return Rewrite(reason,subs=list(SUBS.get(fn_,[])),**kw)
    out={}
    if name=='beam_sort':
        out['zbm_partition_u64']=rw('zbm_partition_u64','the median index (lo + hi) >> 1 is computed by a contract (proof_half: x / 2 for x >= 0, CBMC-checked); the rest are annotations and ghost witnesses')
    if name=='beam_select':
        out['zbm_beam_select']=rw('zbm_beam_select','the packed trial key and its index field are computed by contracts (proof_beam_key, proof_key_index, CBMC-checked); a ghost bound on the index field')
    if name=='beam_trials':
        out['zbm_beam_first_seen']=rw('zbm_beam_first_seen','the multiplicative slot hash and the mask are computed by contracts (proof_seen_slot, proof_and, CBMC-checked)')
        out['proof_beam_trials']=rw('proof_beam_trials','the per-block trial generation of zbm_decide_chunk_beam as its own function: the memsets and the mask, hash and key arithmetic are contracts; bonus rows are indexed directly',
                                    source='zbm_decide_chunk_beam',piece=(BLOCK_START,BLOCK_END),before='{ int j, k;',after='return nt; }')
    if name=='beam_decide':
        out['zbm_decide_chunk_beam']=Rewrite('zbm_decide_chunk_beam with the per-block trial generation called through proof_beam_trials and field-wise trace row helper proof_store_trace_row; memset and memcpy through footprint models; ghost beam widths',
            subs=[('cut',BLOCK_START,BLOCK_END,'int nt = proof_beam_trials(state, chunk_src, i, first, width, prev, np, seen, trials);')]+list(SUBS.get('zbm_decide_chunk_beam',[])))
    if name=='beam_builder':
        out['zbm_build_compressed_chunk_beam']=rw('zbm_build_compressed_chunk_beam','header pointer, memsets through contracts; a local prefix array passed to the row decide and literal writer as a read-only proof argument')
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--only',choices=('sort','select','trials','decide','builder'))
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    source=Path('crates/lzbitmap/csrc/libzbitmap.c').read_text()
    output=Path('harness/build/proofs-frama-beam');output.mkdir(parents=True,exist_ok=True)
    targets=[('beam_sort',generate_sort,['zbm_partition_u64','zbm_select_u64','zbm_sort_u64']),
             ('beam_select',generate_select,['zbm_beam_cmp','zbm_beam_select']),
             ('beam_trials',generate_trials,['zbm_beam_first_seen','proof_beam_trials']),
             ('beam_decide',generate_decide,['proof_trace_sep','proof_store_trace_row','zbm_decide_chunk_beam']),
             ('beam_builder',generate_builder,['proof_copy_snap','proof_live_counts','proof_stride_bound','proof_unfold_cands_ok','proof_fold_cands_ok','zbm_build_compressed_chunk_beam'])]
    for name,gen,funcs in targets:
        if args.only and not name.endswith(args.only):
            continue
        g=gen(source)
        if args.emit:
            (output/(name+'.c')).write_text(g)
            continue
        verify(name,g,output,funcs,1,split=True,
               timeout=150 if name in ('beam_select','beam_decide','beam_builder') else 60,
               parallelism=8,
               harness_functions=('proof_copy_snap','proof_live_counts','proof_stride_bound','proof_unfold_cands_ok','proof_fold_cands_ok') if name=='beam_builder' else ('proof_trace_sep','proof_store_trace_row') if name=='beam_decide' else (),
               allowed_warnings=POINTER_FRAMES,transformed=declared_rewrites(name))
    if args.mutants and not args.emit:
        for tag,name,old,new in MUTANTS:
            gen,funcs=[(g,f) for n,g,f in targets if n==name][0]
            if old==BLOCK_END:
                # The trial-block cut ends at this check, so mutate the generated text.
                g=gen(source)
                assert g.count(old)==1,old
                g=g.replace(old,new)
            else:
                assert source.count(old)==1,old
                g=gen(source.replace(old,new))
            verify(tag,g,output,funcs,20,False,split=True,allowed_warnings=POINTER_FRAMES)
        for tag,old,new in BUILDER_MUTANTS:
            verify(tag,generate_builder(source,(old,new)),output,['zbm_build_compressed_chunk_beam'],50,False,
                   split=True,allowed_warnings=POINTER_FRAMES)


if __name__=='__main__':
    main()
