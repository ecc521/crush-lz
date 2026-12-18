#!/usr/bin/env python3
"""Shipping run_dp_range (the optimal parse's iteration driver): max_tuples,
termination and callee composition. Its callees carry the contracts proved
by lzfse_zopt_seed_greedy.py, lzfse_zopt_dp_forward.py and
lzfse_zopt_backtrack.py."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import lzfse_zopt_dp_common as common

STUBS = r'''
/*@ predicate cand_ok(lzfse_zopt_scratch *z, integer cstride, integer limit) =
      \forall integer j; 0 <= j < limit ==> z->cand_count[j] <= cstride &&
        (\forall integer k; 0 <= k < z->cand_count[j] ==>
           0 <= (z->cand_len[j * cstride + k] & 65535) <= 2359 &&
           0 <= (z->cand_len[j * cstride + k] >> 16) < 64 &&
           1 <= z->cand_dist[j * cstride + k] <= j);
    predicate tiles(uint32_t *L, uint32_t *M, uint32_t *D, integer n, integer start, integer end) =
      0 <= n && tsum(L, M, n) == end - start &&
      \forall integer t; 0 <= t < n ==> M[t] > 0 ==> 1 <= D[t] <= start + tsum(L, M, t) + L[t];
*/

/*@ requires 0 <= value <= 315;
    assigns \nothing;
    ensures \result < 20;
    ensures value == 0 ==> \result == 0;
    ensures value >= 1 ==> \result >= 1;
*/
uint8_t l_base_from_value(int32_t value);

/*@ requires \valid(z);
    requires \valid_read(l_occ + (0 .. 19)) && \valid_read(m_occ + (0 .. 19));
    requires \valid_read(d_occ + (0 .. 63)) && \valid_read(lit_occ + (0 .. 255));
    assigns z->costq_lit[0 .. 255], z->costq_l[0 .. 19], z->costq_m[0 .. 19], z->costq_d[0 .. 63];
    ensures costq_ok(z);
*/
double zopt_refill_costs(lzfse_zopt_scratch *z, const uint32_t *l_occ, const uint32_t *m_occ,
                         const uint32_t *d_occ, const uint32_t *lit_occ);

/*@ requires \valid(s) && \valid(z) && \separated(s, z);
    requires zopt_layout_ok(z);
    requires 0 <= s->src_end <= 65536;
    requires \valid_read(s->src + (0 .. s->src_end - 1));
    requires 0 <= start_pos <= end_pos <= s->src_end;
    requires search_end + 8 <= s->src_end;
    requires (integer)cstride == z->cand_capacity;
    requires cand_ok(z, cstride, search_end < end_pos ? search_end : end_pos);
    requires lmd_seed == \null || \valid_read(lmd_seed + (0 .. 103));
    assigns z->costq_lit[0 .. 255], z->costq_l[0 .. 19], z->costq_m[0 .. 19], z->costq_d[0 .. 63];
    ensures costq_ok(z);
*/
void zopt_seed_costs_greedy(lzfse_encoder_state *s, lzfse_zopt_scratch *z,
                            lzfse_offset start_pos, lzfse_offset end_pos,
                            lzfse_offset search_end, size_t cstride,
                            const uint32_t *lmd_seed);

/*@ requires zopt_layout_ok(z);
    requires costq_ok(z);
    requires \valid(s) && \separated(s, z);
    requires 0 <= s->src_end <= 65536;
    requires \valid_read(s->src + (0 .. s->src_end - 1));
    requires \separated(s->src + (0 .. s->src_end - 1), z, z->dp_nslot + (0 .. 65536));
    requires 0 <= start_pos <= end_pos <= s->src_end;
    requires search_end + 8 <= s->src_end;
    requires (integer)cstride == z->cand_capacity;
    requires 1 <= max_live <= z->dp_nslots;
    requires 0 <= tuple_tax <= 4096;
    requires bucket0 == 0 && 0 <= maxb < 20;
    requires cand_ok(z, cstride, search_end < end_pos ? search_end : end_pos);
    assigns z->dp_cost0[start_pos .. end_pos],
            z->dp_via_len[start_pos .. end_pos],
            z->dp_via_dist[start_pos .. end_pos],
            z->dp_nslot[start_pos .. end_pos],
            z->dp_slot[(start_pos + 1) * z->dp_nslots .. (end_pos + 1) * z->dp_nslots - 1];
    ensures dp_rows_ok(z, start_pos, end_pos);
*/
void zopt_dp_forward(lzfse_encoder_state *s, lzfse_zopt_scratch *z,
                     lzfse_offset start_pos, lzfse_offset end_pos,
                     lzfse_offset search_end, size_t cstride,
                     int max_live, int32_t tuple_tax,
                     const uint8_t bucket0, const uint8_t maxb);

/*@ requires zopt_layout_ok(z);
    requires 0 <= start_pos <= end_pos <= 65536;
    requires bucket0 == 0;
    requires dp_rows_ok(z, start_pos, end_pos);
    assigns z->n_tuples,
            z->rev_len[0 .. z->max_tuples - 1],
            z->rev_dist[0 .. z->max_tuples - 1],
            z->rev_lit_run[0 .. z->max_tuples - 1],
            z->tup_L[0 .. z->max_tuples - 1],
            z->tup_M[0 .. z->max_tuples - 1],
            z->tup_D[0 .. z->max_tuples - 1];
    ensures \result == 0 || \result == 1;
    ensures \result == 0 ==> 1 <= z->n_tuples <= z->max_tuples &&
            tiles(z->tup_L, z->tup_M, z->tup_D, z->n_tuples, start_pos, end_pos);
*/
int zopt_backtrack(lzfse_zopt_scratch *z, lzfse_offset start_pos, lzfse_offset end_pos,
                   const uint8_t bucket0);

/*@ requires \valid_read(tup_L + (start .. end - 1)) && \valid_read(tup_M + (start .. end - 1));
    requires \valid_read(tup_D + (start .. end - 1));
    requires \valid(l_occ + (0 .. 19)) && \valid(m_occ + (0 .. 19));
    requires \valid(d_occ + (0 .. 63)) && \valid(lit_occ + (0 .. 255));
    requires \valid_read(src_base + (0 .. base_pos + tsum(tup_L, tup_M, end) - 1));
    requires start == 0 && 0 <= end && 0 <= base_pos && tiles(tup_L, tup_M, tup_D, end, base_pos, base_pos + tsum(tup_L, tup_M, end));
    assigns l_occ[0 .. 19], m_occ[0 .. 19], d_occ[0 .. 63], lit_occ[0 .. 255];
*/
void tally_tuple_subrange(const uint32_t *tup_L, const uint32_t *tup_M, const uint32_t *tup_D,
                          int32_t start, int32_t end, const uint8_t *src_base, lzfse_offset base_pos,
                          uint32_t *l_occ, uint32_t *m_occ, uint32_t *d_occ, uint32_t *lit_occ);

/*@ requires n >= 0 && \valid(dst + (0 .. n - 1)) && \valid_read(src + (0 .. n - 1));
    requires \separated(dst + (0 .. n - 1), src + (0 .. n - 1));
    assigns dst[0 .. n - 1];
    ensures \forall integer i; 0 <= i < n ==> dst[i] == src[i];
*/
void proof_copy_u32(uint32_t *dst, const uint32_t *src, size_t n);
'''

TRANSFORMED = {
    'run_dp_range': 'the three memcpy calls of tup_L/M/D into best_tup_L/M/D become proof_copy_u32 '
                    'with the same footprint (n_tuples elements); generate() asserts the three '
                    'shipping statements verbatim. proof_copy_u32 is C memcpy semantics on '
                    'uint32_t arrays and has no enforcing proof.',
}

COPIES = [
    ('memcpy(z->best_tup_L, z->tup_L, sizeof(uint32_t) * (size_t)z->n_tuples);',
     'proof_copy_u32(z->best_tup_L, z->tup_L, (size_t)z->n_tuples);'),
    ('memcpy(z->best_tup_M, z->tup_M, sizeof(uint32_t) * (size_t)z->n_tuples);',
     'proof_copy_u32(z->best_tup_M, z->tup_M, (size_t)z->n_tuples);'),
    ('memcpy(z->best_tup_D, z->tup_D, sizeof(uint32_t) * (size_t)z->n_tuples);',
     'proof_copy_u32(z->best_tup_D, z->tup_D, (size_t)z->n_tuples);'),
]


def generate(source, mutant=None):
    start = source.index('{\n  const uint8_t bucket0 = l_base_from_value(0);\n  const uint8_t maxb')
    end = source.index('\n  return 1;\n}\n', start) + len('\n  return 1;\n}\n')
    fn = source[start:end]
    for old, new in COPIES:
        assert fn.count(old) == 1, old
        fn = fn.replace(old, new)
    anchor = '  for (int iter = 0; iter < iters; iter++) {'
    assert fn.count(anchor) == 1
    fn = fn.replace(anchor, '''  /*@ loop invariant 0 <= iter <= iters;
      loop invariant 0 <= z->best_n_tuples <= z->max_tuples;
      loop invariant z->best_n_tuples == 0 ||
        tiles(z->best_tup_L, z->best_tup_M, z->best_tup_D, z->best_n_tuples, start_pos, end_pos);
      loop invariant z->max_tuples == \\at(z->max_tuples, Pre);
      loop invariant z->cand_capacity == \\at(z->cand_capacity, Pre);
      loop invariant z->dp_nslots == \\at(z->dp_nslots, Pre);
      loop invariant z->max_live_buckets == \\at(z->max_live_buckets, Pre);
      loop invariant z->tuple_tax == \\at(z->tuple_tax, Pre);
      loop invariant costq_ok(z);
      loop invariant zopt_layout_ok(z);
      loop assigns iter, have_prev_iter_cost, prev_iter_cost, best_cost,
                   z->best_n_tuples, z->n_tuples,
                   z->costq_lit[0 .. 255], z->costq_l[0 .. 19], z->costq_m[0 .. 19], z->costq_d[0 .. 63],
                   z->l_occ[0 .. 19], z->m_occ[0 .. 19], z->d_occ[0 .. 63], z->lit_occ[0 .. 255],
                   z->dp_cost0[start_pos .. end_pos], z->dp_via_len[start_pos .. end_pos],
                   z->dp_via_dist[start_pos .. end_pos], z->dp_nslot[start_pos .. end_pos],
                   z->dp_slot[(start_pos + 1) * z->dp_nslots .. (end_pos + 1) * z->dp_nslots - 1],
                   z->rev_len[0 .. z->max_tuples - 1], z->rev_dist[0 .. z->max_tuples - 1],
                   z->rev_lit_run[0 .. z->max_tuples - 1],
                   z->tup_L[0 .. z->max_tuples - 1], z->tup_M[0 .. z->max_tuples - 1],
                   z->tup_D[0 .. z->max_tuples - 1],
                   z->best_tup_L[0 .. z->max_tuples - 1], z->best_tup_M[0 .. z->max_tuples - 1],
                   z->best_tup_D[0 .. z->max_tuples - 1];
      loop variant iters - iter;
  */
''' + anchor)
    if mutant == 'overflow_unchecked':
        fn = fn.replace('if (zopt_backtrack(z, start_pos, end_pos, bucket0)) return 0;',
                        'zopt_backtrack(z, start_pos, end_pos, bucket0);', 1)
    elif mutant == 'best_n_too_big':
        fn = fn.replace('z->best_n_tuples = z->n_tuples;', 'z->best_n_tuples = z->n_tuples + 1;', 1)
    contract = r'''
/*@ requires zopt_layout_ok(z);
    requires \valid(s) && \separated(s, z);
    requires 0 <= s->src_end <= 65536;
    requires \valid_read(s->src + (0 .. s->src_end - 1));
    requires \separated(s->src + (0 .. s->src_end - 1), z, z->dp_nslot + (0 .. 65536));
    requires 0 <= start_pos <= end_pos <= s->src_end;
    requires search_end + 8 <= s->src_end;
    requires (integer)cstride == z->cand_capacity;
    requires 1 <= z->max_live_buckets <= z->dp_nslots;
    requires 0 <= z->tuple_tax <= 4096;
    requires cand_ok(z, cstride, search_end < end_pos ? search_end : end_pos);
    requires lmd_seed == \null || \valid_read(lmd_seed + (0 .. 103));
    requires pre_l_occ == \null || (\valid_read(pre_l_occ + (0 .. 19)) && \valid_read(pre_m_occ + (0 .. 19)) &&
                                    \valid_read(pre_d_occ + (0 .. 63)) && \valid_read(pre_lit_occ + (0 .. 255)));
    assigns z->costq_lit[0 .. 255], z->costq_l[0 .. 19], z->costq_m[0 .. 19], z->costq_d[0 .. 63],
            z->best_n_tuples, z->n_tuples,
            z->l_occ[0 .. 19], z->m_occ[0 .. 19], z->d_occ[0 .. 63], z->lit_occ[0 .. 255],
            z->dp_cost0[start_pos .. end_pos], z->dp_via_len[start_pos .. end_pos],
            z->dp_via_dist[start_pos .. end_pos], z->dp_nslot[start_pos .. end_pos],
            z->dp_slot[(start_pos + 1) * z->dp_nslots .. (end_pos + 1) * z->dp_nslots - 1],
            z->rev_len[0 .. z->max_tuples - 1], z->rev_dist[0 .. z->max_tuples - 1],
            z->rev_lit_run[0 .. z->max_tuples - 1],
            z->tup_L[0 .. z->max_tuples - 1], z->tup_M[0 .. z->max_tuples - 1],
            z->tup_D[0 .. z->max_tuples - 1],
            z->best_tup_L[0 .. z->max_tuples - 1], z->best_tup_M[0 .. z->max_tuples - 1],
            z->best_tup_D[0 .. z->max_tuples - 1];
    ensures \result == 0 || \result == 1;
    ensures \result == 1 ==> 0 <= z->best_n_tuples <= z->max_tuples;
    ensures \result == 1 ==> (z->best_n_tuples == 0 ||
        tiles(z->best_tup_L, z->best_tup_M, z->best_tup_D, z->best_n_tuples, start_pos, end_pos));
*/
int run_dp_range(lzfse_encoder_state *s, lzfse_zopt_scratch *z,
                 lzfse_offset start_pos, lzfse_offset end_pos,
                 lzfse_offset search_end, size_t cstride,
                 int max_iters,
                 const uint32_t *pre_l_occ, const uint32_t *pre_m_occ,
                 const uint32_t *pre_d_occ, const uint32_t *pre_lit_occ,
                 const uint32_t *lmd_seed) '''
    return common.DEFINES + common.TYPES + common.TSUM + common.PREDICATES + STUBS + contract + fn


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzfse_encode_base.c').read_text()
    output = root / 'harness/build/proofs-frama-lzfse-run-dp-range'
    output.mkdir(parents=True, exist_ok=True)
    verify('lzfse_run_dp_range', generate(source), output, ['run_dp_range'], 10, split=False,
           timeout=30, transformed=TRANSFORMED)
    if args.mutants:
        for m in ('overflow_unchecked', 'best_n_too_big'):
            verify('lzfse_run_dp_range_' + m, generate(source, mutant=m), output, ['run_dp_range'], 10, False,
                   split=False, timeout=5, parallelism=2, transformed=TRANSFORMED)


if __name__ == '__main__':
    main()
