#!/usr/bin/env python3
"""Shipping lzvn_pareto_total_cost minimum cost search and bounds proof."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl


def generate(source, header, mutant=None):
    start = source.index('{\n  int32_t cnt = p->count[end_pos];')
    end = source.index('\n}\n\n/*! Commits the tuple sequence', start)
    fn_body = source[start:end + 2]

    loop_target = '  for (int32_t s = 0; s < cnt; s++)\n    if (s_end[s].cost < best)\n      best = s_end[s].cost;'
    assert loop_target in fn_body
    loop_replacement = r'''  /*@ loop invariant 0 <= s <= cnt;
      loop invariant s_end == p->slots + end_pos * p->k_cap;
      loop invariant s == 0 ==> best == 2147483647;
      loop invariant (\forall integer i; 0 <= i < s ==> best <= p->slots[end_pos * p->k_cap + i].cost);
      loop assigns s, best;
      loop variant cnt - s;
  */
  for (int32_t s = 0; s < cnt; s++)
    if (s_end[s].cost < best)
      best = s_end[s].cost;'''
    fn_body = fn_body.replace(loop_target, loop_replacement)

    count_check = 'if ((uint32_t)cnt > (uint32_t)p->k_cap)\n    return -1;\n'
    assert count_check in fn_body
    fn_body = fn_body.replace(count_check, count_check + '  /*@ assert 0 <= cnt <= p->k_cap; */\n', 1)
    range_check = '  if ((uint32_t)best > 1000000u)\n    return -1;\n'
    assert range_check in fn_body
    fn_body = fn_body.replace(range_check, '  /*@ assert cnt == 0 ==> best == 2147483647; */\n' + range_check +
                              '  /*@ assert 0 <= best <= 1000000 && 0 < cnt; */\n', 1)

    if mutant == 'early_stop':
        fn_body = fn_body.replace('for (int32_t s = 0; s < cnt; s++)',
                                  'for (int32_t s = 0; s < cnt - 1; s++)', 1)
    elif mutant == 'oob_count':
        fn_body = fn_body.replace('if ((uint32_t)cnt > (uint32_t)p->k_cap)\n    return -1;\n', '', 1)
    elif mutant == 'inverted_check':
        fn_body = fn_body.replace('if (s_end[s].cost < best)',
                                  'if (s_end[s].cost > best)', 1)
    elif mutant == 'no_range_check':
        assert 'if ((uint32_t)best > 1000000u)' in fn_body
        fn_body = fn_body.replace('if ((uint32_t)best > 1000000u)', 'if (0)', 1)

    acsl_contract = r'''
/*@ requires \valid_read(p);
    requires 1 <= p->k_cap <= 32;
    requires 0 <= end_pos <= 65536;
    requires \valid_read(p->count + (0 .. 65536));
    requires \valid_read(p->slots + (0 .. (65537 * p->k_cap - 1)));
    assigns \nothing;
    ensures -1 <= \result <= 1000000;
    ensures \result >= 0 ==> (0 < p->count[end_pos] <= p->k_cap &&
            (\forall integer i; 0 <= i < p->count[end_pos] ==> \result <= p->slots[end_pos * p->k_cap + i].cost));
*/
int32_t lzvn_pareto_total_cost(lzvn_pareto_scratch *p, int32_t end_pos) '''
    body = acsl_contract + fn_body

    header_text = r'''
#include <stdint.h>
#include <stddef.h>

#define INT32_MAX 2147483647
#define LZVN_ZOPT_BLOCK_SIZE 65536
#define LZVN_PARETO_MAX_K 32

typedef struct {
  int32_t cost;
  int32_t run_len;
  int32_t last_dist;
  int32_t via_len;
  int32_t via_dist;
  int32_t src_slot;
  int32_t run_start_pos;
  int32_t run_start_slot;
} lzvn_pareto_slot;

typedef struct {
  int32_t k_cap;
  int32_t *count;
  int32_t *worst_cost;
  lzvn_pareto_slot *slots;
} lzvn_pareto_scratch;
'''
    macros = cbmc_acsl.define_macros(header, ['LZVN_PARETO_ROWS'])
    clauses = cbmc_acsl.function_clauses(proof_variant(source), 'lzvn_pareto_total_cost')
    bridge = cbmc_acsl.bridge(
        'proof_pareto_total_cost_cbmc_contract',
        'int32_t proof_pareto_total_cost_cbmc_contract(lzvn_pareto_scratch *p, int32_t end_pos)',
        'return lzvn_pareto_total_cost(p, end_pos);', clauses, macros)
    return header_text + body + bridge


def proof_variant(source):
    """The LZVN_OPTIMAL_PROOF prototype and its CBMC contract, without the
    shipping prototype that follows #else."""
    start = source.index('static __attribute__((noinline)) int32_t lzvn_pareto_total_cost(')
    return source[start:source.index('\n#else\n', start)] + '\n{'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzvn_encode_base.c').read_text()
    header = (root / 'crates/crushlzfse/csrc/lzvn_encode_base.h').read_text()
    output = root / 'harness/build/proofs-frama-lzvn-pareto-total-cost'
    output.mkdir(parents=True, exist_ok=True)
    PROVED = ['lzvn_pareto_total_cost', 'proof_pareto_total_cost_cbmc_contract']
    verify('lzvn_pareto_total_cost', generate(source, header), output, PROVED, 10, split=True, timeout=120,
           harness_functions=['proof_pareto_total_cost_cbmc_contract'])

    if args.mutants:
        verify('lzvn_pareto_total_cost_early_stop',
               generate(source, header, mutant='early_stop'),
               output, ['lzvn_pareto_total_cost'], 10, False,
               split=False, timeout=5, parallelism=2)

        verify('lzvn_pareto_total_cost_oob_count',
               generate(source, header, mutant='oob_count'),
               output, ['lzvn_pareto_total_cost'], 10, False,
               split=False, timeout=5, parallelism=2)

        verify('lzvn_pareto_total_cost_inverted_check',
               generate(source, header, mutant='inverted_check'),
               output, ['lzvn_pareto_total_cost'], 10, False,
               split=False, timeout=5, parallelism=2)

        verify('lzvn_pareto_total_cost_no_range_check',
               generate(source, header, mutant='no_range_check'),
               output, ['lzvn_pareto_total_cost'], 10, False,
               split=False, timeout=5, parallelism=2)


if __name__ == '__main__':
    main()
