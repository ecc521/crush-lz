#!/usr/bin/env python3
"""Shipping lzvn_pareto_backtrack: best end state, backtrack through the
via and run-start links and tuple reversal. Every link it follows is range
checked, so its memory safety needs nothing of the DP table but its layout:
a broken link returns 0 instead of reading outside the table. Proves spatial
safety, termination, the footprint it writes and the tuple count bound."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import lzvn_pareto_acsl_common as acsl

MT = 'z->max_tuples'
SLOTS_END = '65537 * p->k_cap - 1'

ZOPT_TYPE = r'''
typedef struct {
  int32_t max_tuples;
  int32_t n_tuples;
  uint32_t *tup_L;
  uint32_t *tup_M;
  uint32_t *tup_D;
  int32_t *rev_len;
  int32_t *rev_dist;
  int32_t *rev_lit_run;
} lzvn_zopt_scratch;
'''

CONTRACT = f'''
/*@ requires \\valid(z) && \\valid_read(p);
    requires 1 <= p->k_cap <= 32;
    requires 0 <= start_pos <= end_pos <= 65536;
    requires 0 < {MT} <= 32769;
    requires \\valid_read(p->count + (0 .. 65536));
    requires \\valid_read(p->slots + (0 .. {SLOTS_END}));
    requires \\valid(z->tup_L + (0 .. {MT} - 1)) && \\valid(z->tup_M + (0 .. {MT} - 1)) &&
             \\valid(z->tup_D + (0 .. {MT} - 1));
    requires \\valid(z->rev_len + (0 .. {MT} - 1)) && \\valid(z->rev_dist + (0 .. {MT} - 1)) &&
             \\valid(z->rev_lit_run + (0 .. {MT} - 1));
    requires \\separated(z, p->count + (0 .. 65536), p->slots + (0 .. {SLOTS_END}),
                        z->rev_len + (0 .. {MT} - 1), z->rev_dist + (0 .. {MT} - 1),
                        z->rev_lit_run + (0 .. {MT} - 1));
    requires \\separated(z->tup_L + (0 .. {MT} - 1), z->tup_M + (0 .. {MT} - 1),
                        z->tup_D + (0 .. {MT} - 1), z, p->count + (0 .. 65536),
                        p->slots + (0 .. {SLOTS_END}), z->rev_len + (0 .. {MT} - 1),
                        z->rev_dist + (0 .. {MT} - 1), z->rev_lit_run + (0 .. {MT} - 1));
    assigns z->n_tuples,
            z->tup_L[0 .. {MT} - 1], z->tup_M[0 .. {MT} - 1], z->tup_D[0 .. {MT} - 1],
            z->rev_len[0 .. {MT} - 1], z->rev_dist[0 .. {MT} - 1],
            z->rev_lit_run[0 .. {MT} - 1];
    ensures \\result == 0 || \\result == 1;
    ensures \\result == 1 ==> 0 <= z->n_tuples <= {MT};
*/
'''

PICK_LOOP = '''  /*@ loop invariant 1 <= s <= pf_count;
      loop invariant 0 <= best_slot < pf_count;
      loop assigns s, best_slot;
      loop variant pf_count - s;
  */
'''

BACK_LOOP = '''  /*@ loop invariant 0 <= n_rev <= max_tuples;
      loop invariant start_pos <= cursor <= end_pos;
      loop invariant 0 <= slot < k_cap;
      loop assigns n_rev, cursor, slot, rev_len[0 .. max_tuples - 1], rev_dist[0 .. max_tuples - 1],
                   rev_lit_run[0 .. max_tuples - 1];
      loop variant max_tuples - n_rev;
  */
'''

REVERSE_LOOP = '''  /*@ loop invariant 0 <= t <= n_rev <= max_tuples;
      loop assigns t, tup_L[0 .. max_tuples - 1], tup_M[0 .. max_tuples - 1], tup_D[0 .. max_tuples - 1];
      loop variant n_rev - t;
  */
'''

ROW_AT = r'''
/*@ ghost
  /@ requires 0 <= x <= 65536 && 1 <= k <= 32 && 0 <= t < k;
     assigns \nothing;
     ensures 0 <= x*k + t < 65537*k && (size_t)x * (size_t)k + (size_t)t == x*k + t;
  @/
  void lzvn_proof_row_at(int x, int k, int t) {
    /@ assert x*k <= 65536*k; @/
  }
*/
'''


def sub(text, old, new, count=1):
    assert text.count(old) == count, (old, text.count(old))
    return text.replace(old, new)


def generate(source, mutant=None):
    start = source.index('static __attribute__((noinline)) int lzvn_pareto_backtrack(')
    end = source.index('\n}\n', start) + 3
    body = source[start:end]
    body = sub(body, 'static __attribute__((noinline)) int', 'int')
    body = sub(body, '  for (int32_t s = 1; s < pf_count; s++)', PICK_LOOP + '  for (int32_t s = 1; s < pf_count; s++)')
    body = sub(body, '  while (cursor > start_pos) {\n', BACK_LOOP + '  while (cursor > start_pos) {\n')
    body = sub(body, '  for (int32_t t = 0; t < n_rev; t++) {', REVERSE_LOOP + '  for (int32_t t = 0; t < n_rev; t++) {')
    for line, x, t in (('  lzvn_pareto_slot *s_end = p->slots', 'end_pos', '0'),
                       ('    lzvn_pareto_slot *s_cur = p->slots', 'cursor', 'slot'),
                       ('      lzvn_pareto_slot *s_src = p->slots', 'source', 'src_slot_idx')):
        indent = line[:len(line) - len(line.lstrip())]
        body = sub(body, line, f'{indent}/*@ ghost lzvn_proof_row_at({x}, k_cap, {t}); */\n' + line)
    if mutant == 'no_tuple_limit':
        body = sub(body, '    if (n_rev >= max_tuples)\n      return 0;\n', '')
    elif mutant == 'no_source_check':
        body = sub(body, '      if (via_len > cursor - start_pos)\n        return 0;\n', '')
    elif mutant == 'no_src_slot_check':
        body = sub(body, '      if (src_slot_idx < 0 || src_slot_idx >= k_cap)\n        return 0;\n', '')
    elif mutant == 'no_count_check':
        body = sub(body, 'if (pf_count <= 0 || pf_count > k_cap)', 'if (pf_count <= 0)')
    return CONTRACT + body


def generate_all(source, mutant=None):
    return ('\n#include <stdint.h>\n#include <stddef.h>\n' + acsl.TYPES + ZOPT_TYPE + ROW_AT +
            generate(source, mutant))


PROVED = ['lzvn_pareto_backtrack', 'lzvn_proof_row_at']


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzvn_encode_base.c').read_text()
    output = root / 'harness/build/proofs-frama-lzvn-pareto-backtrack'
    output.mkdir(parents=True, exist_ok=True)
    verify('pareto_backtrack', generate_all(source), output, PROVED, 10, split=True, timeout=60,
           harness_functions=['lzvn_proof_row_at'])
    if args.mutants:
        for mutant in ('no_tuple_limit', 'no_source_check', 'no_src_slot_check',
                       'no_count_check'):
            verify('pareto_backtrack_' + mutant, generate_all(source, mutant), output, PROVED, 10, False,
                   harness_functions=['lzvn_proof_row_at'], split=False, timeout=20, parallelism=2)


if __name__ == '__main__':
    main()
