"""ACSL shared by the LZFSE optimal-parse DP proofs (lzfse_run_dp_range.py,
lzfse_zopt_backtrack.py, lzfse_zopt_dp_forward.py, lzfse_zopt_seed_greedy.py,
lzfse_tally_tuple_subrange.py): the scratch model, the DP row invariant and
the tuple-sum axioms.

The model struct lists only the fields the DP functions touch; the real
struct (lzfse_zopt.h) has more. `zopt_layout_ok` is the memory layout
lzfse_zopt_scratch_init carves, at the real array lengths, so a caller that
holds the layout holds every region these functions touch."""

DEFINES = r'''
#include <stdint.h>
#include <stddef.h>

#define LZFSE_ENCODE_L_SYMBOLS 20
#define LZFSE_ENCODE_M_SYMBOLS 20
#define LZFSE_ENCODE_D_SYMBOLS 64
#define LZFSE_ENCODE_MAX_L_VALUE 315
#define LZFSE_ENCODE_MAX_M_VALUE 2359
#define LZFSE_ENCODE_MAX_D_VALUE 262139
#define ZOPT_MIN_MATCH_LEN 3
#define ZOPT_MIN_REPEAT_MATCH_LEN 2
#define ZOPT_SUBLEN_WINDOW 4
#define ZOPT_PRICE_UNREACHABLE INT32_MAX
#define ZOPT_PRICE_UNREACHABLE_THRESHOLD (INT32_MAX - (1 << 16))
#define LZFSE_INLINE static inline
typedef int64_t lzfse_offset;
'''

TYPES = r'''
typedef struct {
  const uint8_t *src;
  lzfse_offset src_end;
} lzfse_encoder_state;

typedef struct {
  int32_t cost;
  int32_t last_dist;
  int16_t run_len;
  int8_t  bucket;
  int8_t  prev_bucket;
} lzfse_dp_slot;

typedef struct {
  int32_t search_depth;
  int32_t iterations;
  int32_t max_live_buckets;
  int32_t tuple_tax;
  int32_t cand_capacity;
  int32_t max_tuples;
  int32_t dp_nslots;
  int32_t *cand_len;
  int32_t *cand_dist;
  uint16_t *cand_count;
  int32_t costq_lit[256];
  int32_t costq_l[LZFSE_ENCODE_L_SYMBOLS];
  int32_t costq_m[LZFSE_ENCODE_M_SYMBOLS];
  int32_t costq_d[LZFSE_ENCODE_D_SYMBOLS];
  uint8_t *dp_nslot;
  lzfse_dp_slot *dp_slot;
  int32_t *dp_via_len;
  int32_t *dp_via_dist;
  int32_t *dp_cost0;
  int32_t *dp_dist0;
  uint32_t *tup_L;
  uint32_t *tup_M;
  uint32_t *tup_D;
  int32_t n_tuples;
  uint32_t *best_tup_L;
  uint32_t *best_tup_M;
  uint32_t *best_tup_D;
  int32_t best_n_tuples;
  uint32_t l_occ[LZFSE_ENCODE_L_SYMBOLS];
  uint32_t m_occ[LZFSE_ENCODE_M_SYMBOLS];
  uint32_t d_occ[LZFSE_ENCODE_D_SYMBOLS];
  uint32_t lit_occ[256];
  int32_t *rev_len;
  int32_t *rev_dist;
  int32_t *rev_lit_run;
} lzfse_zopt_scratch;
'''

# tsum(L, M, n): sum of L[t] + M[t] over the first n tuples (the rsum pattern
# of lzfse_table_search.py: zero and step are its definition, frame is an
# induction WP lacks).
TSUM = r'''
/*@ axiomatic TupleSum {
      logic integer tsum{L}(uint32_t *a, uint32_t *b, integer n) reads a[0 .. n - 1], b[0 .. n - 1];
      axiom tsum_zero{L}: \forall uint32_t *a, *b; tsum(a, b, 0) == 0;
      axiom tsum_step{L}: \forall uint32_t *a, *b, integer n; 0 <= n ==>
        tsum(a, b, n + 1) == tsum(a, b, n) + a[n] + b[n];
      axiom tsum_frame{L1,L2}: \forall uint32_t *a, *b, integer n; 0 <= n ==>
        (\forall integer i; 0 <= i < n ==> \at(a[i],L1) == \at(a[i],L2) && \at(b[i],L1) == \at(b[i],L2)) ==>
        tsum{L1}(a, b, n) == tsum{L2}(a, b, n);
    }
*/
'''


UNR = '2147483647'


def lo(p, start='start_pos'):
    return f'(-6144 * (({p}) - {start}))'


def hi(p, start='start_pos'):
    return f'(20000 * (({p}) - {start}))'


# Nonlinear row arithmetic the provers need: p * n + t addressing.
PREDICATES = r"""
/*@ lemma mul_mono: \forall integer a, b, n; 0 <= n ==> a <= b ==> a * n <= b * n;
    lemma mul_bound: \forall integer a, b; 0 <= a <= 65536 ==> 0 <= b <= 20 ==> 0 <= a * b <= 1310720;
    lemma row_bound: \forall integer n, p, e; 0 <= n ==> 0 <= p <= e ==> p * n + n <= (e + 1) * n;
    lemma row_end: \forall integer n, p, i, t;
      n > 0 ==> 0 <= p <= i ==> 0 <= t < n ==> p * n + t < (i + 1) * n;
    lemma row_uniq: \forall integer n, p, q, t, u;
      n > 0 ==> 0 <= t < n ==> 0 <= u < n ==> p * n + t == q * n + u ==> p == q && t == u;
*/
"""


def slot_text(r, t, lo_, hi_, live):
    """One slot's invariant: encodable bucket and run, bounded cost, and a
    bucket-0 predecessor whenever prev_bucket is 0."""
    cost = f'{lo_} <= {r}[{t}].cost <= {hi_} && ' if lo_ is not None else ''
    return (f'1 <= {r}[{t}].bucket < 20 && 0 <= {r}[{t}].run_len <= 315 && '
            f'{cost}(({live}) || {r}[{t}].prev_bucket != 0)')


def row_text(r, n, lo_, hi_, live, t='t'):
    return f'\\forall integer {t}; 0 <= {t} < {n} ==> ({slot_text(r, t, lo_, hi_, live)})'


def core_clauses(z='z', s='start_pos', e='end_pos', costs=True):
    """What lzfse_zopt_dp_forward leaves for [s, e] and zopt_backtrack
    relies on, as separate clauses (all expanded: provers do not unfold
    predicates)."""
    cost0 = [f'\\forall integer p; {s} <= p <= {e} ==> {z}->dp_cost0[p] == {UNR} || '
             f'({lo("p", s)} <= {z}->dp_cost0[p] <= {hi("p", s)})'] if costs else []
    return [
        f'{z}->dp_cost0[{s}] == 0',
        f'\\forall integer p; {s} <= p <= {e} ==> 0 <= {z}->dp_nslot[p] <= {z}->dp_nslots',
        f'\\forall integer p; {s} < p <= {e} && {z}->dp_cost0[p] < {UNR} ==> '
        f'1 <= {z}->dp_via_len[p] <= p - {s} && 1 <= {z}->dp_via_dist[p] <= p - {z}->dp_via_len[p]',
    ] + cost0 + [
        f'\\forall integer p; {s} <= p <= {e} ==> ' + row_text(
            f'{z}->dp_slot', f'{z}->dp_nslot[p]', lo('p', s) if costs else None, hi('p', s),
            f'p == {s} || {z}->dp_cost0[p - 1] < {UNR}').replace(
            f'{z}->dp_slot[t]', f'{z}->dp_slot[p * {z}->dp_nslots + t]').replace(
            f'{z}->dp_slot[t]', f'{z}->dp_slot[p * {z}->dp_nslots + t]'),
    ]


def reach_clause(z='z', s='start_pos', upto='end_pos'):
    return f'\\forall integer p; {s} <= p <= {upto} ==> {z}->dp_cost0[p] < {UNR} || {z}->dp_nslot[p] > 0'


def tiles_clauses(L, M, D, n, s, e):
    return [
        f'0 <= {n} && tsum({L}, {M}, {n}) == {e} - {s}',
        f'\\forall integer t; 0 <= t < {n} ==> {M}[t] > 0 ==> 1 <= {D}[t] <= {s} + tsum({L}, {M}, t) + {L}[t]',
    ]


def cand_clauses(z, cstride, limit):
    return [
        f'\\forall integer j; 0 <= j < {limit} ==> {z}->cand_count[j] <= {cstride}',
        f'\\forall integer j, k; 0 <= j < {limit} && 0 <= k < {z}->cand_count[j] ==> '
        f'0 <= ({z}->cand_len[j * {cstride} + k] & 65535) <= 2359 && '
        f'0 <= ({z}->cand_len[j * {cstride} + k] >> 16) < 64 && '
        f'1 <= {z}->cand_dist[j * {cstride} + k] <= j',
    ]


def costq_clauses(z='z'):
    return [
        f'\\forall integer i; 0 <= i < 256 ==> 0 <= {z}->costq_lit[i] <= 6144',
        f'\\forall integer i; 0 <= i < 20 ==> 0 <= {z}->costq_l[i] <= 6144',
        f'\\forall integer i; 0 <= i < 20 ==> 0 <= {z}->costq_m[i] <= 6144',
        f'\\forall integer i; 0 <= i < 64 ==> 0 <= {z}->costq_d[i] <= 6144',
    ]


LAYOUT_ARRAYS = {
    'cand_len': '65536 * {z}->cand_capacity', 'cand_dist': '65536 * {z}->cand_capacity',
    'cand_count': '65536', 'dp_cost0': '65537', 'dp_via_len': '65537', 'dp_via_dist': '65537',
    'dp_nslot': '65537', 'dp_slot': '65537 * {z}->dp_nslots',
    'tup_L': '32769', 'tup_M': '32769', 'tup_D': '32769',
    'best_tup_L': '32769', 'best_tup_M': '32769', 'best_tup_D': '32769',
    'rev_len': '32769', 'rev_dist': '32769', 'rev_lit_run': '32769',
}
# WP's typed memory keeps arrays of different element types apart, so only
# arrays of one element type need stating separated (a full \separated over
# every region makes the provers time out on unrelated goals).
LAYOUT_GROUPS = (
    ('cand_len', 'cand_dist', 'dp_cost0', 'dp_via_len', 'dp_via_dist', 'rev_len', 'rev_dist', 'rev_lit_run'),
    ('tup_L', 'tup_M', 'tup_D', 'best_tup_L', 'best_tup_M', 'best_tup_D'),
)


def layout_clauses(z='z', arrays=None, groups=None, zsep=()):
    arrays = list(arrays or LAYOUT_ARRAYS)
    out = [f'\\valid({z})', f'1 <= {z}->dp_nslots <= 20', f'{z}->max_tuples == 32769',
           f'1 <= {z}->cand_capacity <= 64']
    rng = {a: LAYOUT_ARRAYS[a].format(z=z) for a in arrays}
    out += [f'\\valid({z}->{a} + (0 .. {rng[a]} - 1))' for a in arrays]
    out += [f'\\separated({z}, {z}->{a} + (0 .. {rng[a]} - 1))' for a in zsep]
    seen = set()
    for g in (groups if groups is not None else LAYOUT_GROUPS):
        members = [a for a in g if a in arrays]
        # Pairwise \\separated clauses: the provers cope with these where one
        # n-way \\separated over the same arrays makes them give up.
        for i, x in enumerate(members):
            for y in members[i + 1:]:
                if (x, y) not in seen:
                    seen.add((x, y))
                    out.append(f'\\separated({z}->{x} + (0 .. {rng[x]} - 1), {z}->{y} + (0 .. {rng[y]} - 1))')
    return out


def req(clauses, kw='requires', indent='    '):
    return '\n'.join(f'{indent}{kw} {c};' for c in clauses)


def inv(clauses, indent='      '):
    return '\n'.join(f'{indent}loop invariant {c};' for c in clauses)
