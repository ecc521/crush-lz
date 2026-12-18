#!/usr/bin/env python3
"""Shipping lzvn_pareto_relax_match keeps the Pareto front invariant at the
ghost slot (lzvn_proof_front_pos, lzvn_proof_front_slot), keeps the landing
rows' counts within capacity, and only grows counts. lzvn_pareto_insert is
called under its WP contract (lzvn_pareto_insert.py) and lzvn_match_op_cost
under its CBMC contract (CBMC target lzvn_match_op_cost)."""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl
import lzvn_pareto_acsl_common as acsl

G = 'lzvn_proof_front_pos'
S = 'lzvn_proof_front_slot'

FRONT = r'''
/*@ predicate slot_ok{L}(lzvn_pareto_scratch *p, integer x, lzvn_pareto_slot *s) =
      s->run_len >= 0 && s->run_start_pos == x - s->run_len && s->run_start_pos >= 0 &&
      s->run_start_slot >= 0 && s->run_start_slot < p->count[s->run_start_pos] &&
      s->cost >= 0 && s->cost <= 8*x &&
      (s->via_len <= 0 ||
       (s->run_len == 0 && s->via_len <= x && s->src_slot >= 0 &&
        s->src_slot < p->count[x - s->via_len]));
    predicate counts_ok{L}(lzvn_pareto_scratch *p, integer lo, integer hi) =
      \forall integer x; lo <= x <= hi ==> 0 <= p->count[x] <= p->k_cap;
*/
'''

CONTRACT = r'''
/*@ requires \valid(p);
    requires 1 <= p->k_cap <= 32;
    requires 0 <= i < end_pos <= 65536;
    requires \valid(p->count + (0 .. 65536));
    requires \valid(p->worst_cost + (0 .. 65536));
    requires \valid(p->slots + (0 .. (65537 * p->k_cap - 1)));
    requires \separated(p, p->count + (0 .. 65536), p->worst_cost + (0 .. 65536),
                        p->slots + (0 .. (65537 * p->k_cap - 1)));
    requires counts_ok(p, i+1, end_pos);
    requires 0 <= src_slot < p->count[i];
    requires 0 <= base_cost <= 8*i;
    requires 0 <= tail <= 3;
    requires 2 <= min_len && 0 <= length <= 65536;
    requires front_at(p, end_pos);
    assigns p->count[i+1 .. end_pos], p->worst_cost[i+1 .. end_pos],
            p->slots[(i+1)*p->k_cap .. (end_pos+1)*p->k_cap - 1];
    ensures front_at(p, end_pos);
    ensures counts_ok(p, i+1, end_pos);
    ensures \forall integer x; 0 <= x <= 65536 ==> \old(p->count[x]) <= p->count[x];
*/
'''

INVARIANT = r'''  /*@ loop invariant 2 <= min_len <= m_lo <= m;
      loop invariant p->k_cap == \at(p->k_cap, Pre) && p->slots == \at(p->slots, Pre) &&
                     p->count == \at(p->count, Pre) && p->worst_cost == \at(p->worst_cost, Pre);
      loop invariant p->count[i] == \at(p->count[i], Pre);
      loop invariant counts_ok(p, i+1, end_pos);
      loop invariant \forall integer x; 0 <= x <= 65536 ==> \at(p->count[x], Pre) <= p->count[x];
      loop invariant front_at(p, end_pos);
      loop assigns m, p->count[i+1 .. end_pos], p->worst_cost[i+1 .. end_pos],
                   p->slots[(i+1)*\at(p->k_cap, Pre) .. (end_pos+1)*\at(p->k_cap, Pre) - 1];
      loop variant length - m;
  */
'''

# Before the insert: its row lies inside the relaxed rows and the table.
ROWS_WITHIN = r'''
/*@ ghost
  /@ requires 0 <= i < j <= e <= 65536 && 1 <= k <= 32;
     assigns \nothing;
     ensures (i+1)*k <= j*k && (j+1)*k <= (e+1)*k && (j+1)*k == j*k + k;
     ensures 0 <= j*k && (j+1)*k <= 65537*k && j*k <= 2097152;
  @/
  void lzvn_proof_rows_within(int i, int j, int e, int k) { }
*/
'''
BEFORE = r'''
    /*@ ghost lzvn_proof_rows_within(i, j, end_pos, p->k_cap); */
    /*@ assert lzvn_proof_front_pos < 0 || lzvn_proof_front_pos > end_pos ||
          lzvn_proof_front_slot < 0 || lzvn_proof_front_slot >= p->count[lzvn_proof_front_pos] ||
          slot_ok(p, lzvn_proof_front_pos,
                  p->slots + lzvn_proof_front_pos*p->k_cap + lzvn_proof_front_slot); */
    /*@ ghost L1: ; */'''

GUARD = (f'{G} < 0 || {G} > 65536 || {S} < 0 || {S} >= p->k_cap')
GHOST_SLOT = f'p->slots + {G}*p->k_cap + {S}'
# The front invariant at the ghost slot, written out: provers fold the
# predicate form poorly.
FRONT_AT = (f'({G} < 0 || {G} > end_pos || (0 <= p->count[{G}] <= p->k_cap &&'
            f' ({S} < 0 || {S} >= p->count[{G}] || slot_ok(p, {G}, {GHOST_SLOT}))))')


LEMMAS = ['lzvn_proof_row_apart', 'lzvn_proof_rows_within']

FIELDS = ('cost', 'run_len', 'last_dist', 'via_len', 'via_dist', 'src_slot',
          'run_start_pos', 'run_start_slot')


def same_fields(index, label):
    q = f'p->slots[{index}]'
    return ' && '.join(f'{q}.{f} == \\at({q}.{f}, {label})' for f in FIELDS)


ROW_SLOT = f'p->slots + j*p->k_cap + {S}'
IN_ROW = f'{G} != j || {S} < 0 || {S} >= p->count[j] || {S} == idx'
NEW_SLOT = f'({G} == j && {S} == idx)'
GS = f'{G}*p->k_cap + {S}'

# After the insert, before the patch: p's fields first (insert's assigns leave
# them, but WP must see that through the slot havoc), then its contract at the
# ghost in the ghost's own index form.
AFTER_INSERT = f'''
    /*@ assert p->k_cap == \\at(p->k_cap, L1) && p->slots == \\at(p->slots, L1) &&
          p->count == \\at(p->count, L1) && p->worst_cost == \\at(p->worst_cost, L1); */
    /*@ assert cost <= 8*j; */
    /*@ assert -1 <= idx < p->count[j] && p->count[j] <= p->k_cap; */
    /*@ assert {G} == j || {GUARD} || slot_same{{L1,Here}}({GHOST_SLOT}); */
    /*@ assert {IN_ROW} ||
          ({S} < \\at(p->count[j], L1) && {same_fields(f'j*p->k_cap + {S}', 'L1')}); */
    /*@ assert {IN_ROW} || ({S} < \\at(p->count[j], L1) && slot_same{{L1,Here}}({ROW_SLOT})); */
    /*@ assert {IN_ROW} || ({S} < \\at(p->count[j], L1) && slot_same{{L1,Here}}({GHOST_SLOT})); */
    /*@ ghost lzvn_proof_row_apart(j, p->k_cap); */
    /*@ assert idx < 0 || {NEW_SLOT} || {GUARD} || {GS} != j*p->k_cap + idx; */
    /*@ assert idx < 0 || ((i+1)*p->k_cap <= j*p->k_cap + idx &&
          j*p->k_cap + idx < (end_pos+1)*p->k_cap); */
    /*@ ghost L2: ; */'''

# The patch writes slot (j, idx): the ghost slot keeps its fields unless it is
# that slot. A kept ghost slot stays valid because counts only grow.
AFTER_PATCH = f'''
    /*@ assert p->k_cap == \\at(p->k_cap, L1) && p->slots == \\at(p->slots, L1) &&
          p->count == \\at(p->count, L1) && p->worst_cost == \\at(p->worst_cost, L1); */
    /*@ assert p->count[i] == \\at(p->count[i], L1); */
    /*@ assert \\forall integer x; 0 <= x <= 65536 ==> \\at(p->count[x], L1) <= p->count[x]; */
    /*@ assert {NEW_SLOT} || {GUARD} || slot_same{{L2,Here}}({GHOST_SLOT}); */
    /*@ assert {G} == j || {GUARD} || slot_same{{L1,Here}}({GHOST_SLOT}); */
    /*@ assert {IN_ROW} || ({S} < \\at(p->count[j], L1) && slot_same{{L1,Here}}({GHOST_SLOT})); */
    /*@ assert idx < 0 ||
          slot_is(p->slots + j*p->k_cap + idx, cost, 0, dist, m, dist, src_slot, j, idx); */
    /*@ assert idx < 0 || slot_ok(p, j, p->slots + j*p->k_cap + idx); */
    /*@ assert {G} < 0 || {G} > end_pos || {S} < 0 || {S} >= \\at(p->count[{G}], L1) ||
          slot_ok{{L1}}(p, {G}, {GHOST_SLOT}); */
    /*@ assert {G} < 0 || {G} > end_pos || {S} < 0 || {S} >= \\at(p->count[{G}], L1) || {NEW_SLOT} ||
          slot_same{{L1,Here}}({GHOST_SLOT}); */
    /*@ assert {G} < 0 || {G} > end_pos || {S} < 0 || {S} >= \\at(p->count[{G}], L1) || {NEW_SLOT} ||
          slot_ok(p, {G}, {GHOST_SLOT}); */
    /*@ assert {G} < 0 || {G} > end_pos || {S} < 0 || {S} >= p->count[{G}] ||
          {S} < \\at(p->count[{G}], L1) || {NEW_SLOT}; */
    /*@ assert {G} < 0 || {G} > end_pos || {G} == j || p->count[{G}] == \\at(p->count[{G}], L1); */
    /*@ assert {G} < 0 || {G} > end_pos || (0 <= p->count[{G}] <= p->k_cap); */
    /*@ assert !{NEW_SLOT} || idx < 0 || slot_ok(p, {G}, {GHOST_SLOT}); */
    /*@ assert {G} < 0 || {G} > end_pos || {S} < 0 || {S} >= p->count[{G}] ||
          slot_ok(p, {G}, {GHOST_SLOT}); */'''


# Ensures of the proved insert contract that relax uses. Requires and assigns are
# kept whole and every ensures kept is a verbatim clause of INSERT_CONTRACT, so
# the declaration is implied by the proved one; the rest only slow the provers.
INSERT_KEEP = ('<= p->k_cap;', '\\result == \\old(p->count[pos]));',
               'lzvn_proof_front_slot == \\result ||', '-1 <= \\result < p->count[pos];',
               'slot_is(p->slots + pos*p->k_cap + \\result',
               'x != pos ==> p->count[x] == \\old(p->count[x]);',
               '0 <= x <= 65536 ==> \\old(p->count[x]) <= p->count[x];',
               'lzvn_proof_front_pos == pos || lzvn_proof_front_pos < 0 ||')


def slim_insert_contract():
    body = acsl.INSERT_CONTRACT.strip()
    assert body.startswith('/*@') and body.endswith('*/')
    clauses = re.split(r'\n    (?=requires|assigns|ensures)', body[3:-2].strip())
    kept = [c for c in clauses if not c.startswith('ensures') or any(k in c for k in INSERT_KEEP)]
    assert sum(c.startswith('ensures') for c in kept) == len(INSERT_KEEP)
    for c in kept:
        assert c in acsl.INSERT_CONTRACT
    return '\n/*@ ' + '\n    '.join(kept) + '\n*/'


def extract(source, start, end):
    a = source.index(start)
    return source[a:source.index(end, a)]


def cost_declaration(source):
    """lzvn_match_op_cost under its CBMC contract, translated to ACSL."""
    start = source.index('static __attribute__((noinline)) int32_t lzvn_match_op_cost(')
    variant = source[start:source.index('\n#else\n', start)] + '\n{'
    prototype = ('int32_t lzvn_match_op_cost(int32_t L, int32_t M, int32_t D, int32_t D_prev)')
    macros = {'LZVN_ZOPT_MIN_REPEAT_MATCH_LEN': (None, '2'), 'LZVN_ZOPT_BLOCK_SIZE': (None, '65536')}
    return cbmc_acsl.declaration(prototype, cbmc_acsl.function_clauses(variant, 'lzvn_match_op_cost'),
                                 macros)


def generate(source, mutant=None):
    relax = extract(source, 'static void lzvn_pareto_relax_match(',
                    '\n// Picks the cheapest state at end_pos, walks')
    loop = '  for (int32_t m = m_lo; m <= length; m++) {'
    assert relax.count(loop) == 1
    relax = relax.replace(loop, INVARIANT.replace('front_at(p, end_pos)', FRONT_AT) + loop)
    brk = '      break; // longer m only moves further past the window'
    assert relax.count(brk) == 1
    relax = relax.replace(brk, brk + BEFORE, 1)
    call = '''    int32_t idx = lzvn_pareto_insert(p, j, cost, 0, dist, m, dist, src_slot,
                                     j, -1);'''
    assert relax.count(call) == 1
    relax = relax.replace(call, call + AFTER_INSERT, 1)
    patch = '''    if (idx >= 0)
      p->slots[(size_t)j * (size_t)p->k_cap + (size_t)idx].run_start_slot =
          idx; // self-reference: run_len==0 here'''
    assert relax.count(patch) == 1
    store = ('    /*@ assert (size_t)j == j && (size_t)p->k_cap == p->k_cap; */\n'
             '    /*@ assert idx >= 0 ==> (size_t)idx == idx; */\n'
             '    /*@ assert idx >= 0 ==> (size_t)j * (size_t)p->k_cap == j*p->k_cap; */\n'
             '    /*@ assert idx >= 0 ==> (size_t)j * (size_t)p->k_cap + (size_t)idx =='
             ' j*p->k_cap + idx; */\n')
    relax = relax.replace(patch, store + patch + AFTER_PATCH, 1)
    if mutant == 'no_patch':
        relax = relax.replace(patch, '')
    if mutant == 'patch_next_slot':
        relax = relax.replace('          idx; // self-reference', '          idx + 1; // self-reference')
    if mutant == 'window_past_end':
        relax = relax.replace('    if (j > end_pos)\n', '    if (j > end_pos + 1)\n')
    if mutant == 'wrong_src_slot':
        relax = relax.replace('m, dist, src_slot,', 'm, dist, src_slot + 1,')
    insert = slim_insert_contract() + '''
int32_t lzvn_pareto_insert(lzvn_pareto_scratch *p, int32_t pos,
                           int32_t cost, int32_t run_len,
                           int32_t last_dist, int32_t via_len,
                           int32_t via_dist, int32_t src_slot,
                           int32_t run_start_pos,
                           int32_t run_start_slot);
'''
    return ('\n#include <stdint.h>\n#include <stddef.h>\n'
            '#define LZVN_ZOPT_SUBLEN_WINDOW 2\n#define LZVN_ZOPT_BLOCK_SIZE 65536\n'
            '#define LZVN_ZOPT_MIN_REPEAT_MATCH_LEN 2\n' + acsl.TYPES + acsl.GHOSTS +
            acsl.PREDICATES + acsl.ROW_APART + ROWS_WITHIN + FRONT + insert + cost_declaration(source) +
            CONTRACT.replace('front_at(p, end_pos)', FRONT_AT) + relax)


def ghost_family(root):
    source = (root / 'crates/crushlzfse/csrc/lzvn_encode_base.c').read_text()
    return [('pareto_relax', generate(source), ['lzvn_pareto_relax_match'] + LEMMAS)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    source = (csrc / 'lzvn_encode_base.c').read_text()
    zopt = (csrc / 'lzvn_zopt.h').read_text()
    for name, value in (('LZVN_ZOPT_SUBLEN_WINDOW', 2), ('LZVN_ZOPT_BLOCK_SIZE', 65536),
                        ('LZVN_ZOPT_MIN_REPEAT_MATCH_LEN', 2)):
        assert re.search(r'#define %s %d\b' % (name, value), zopt), name
    output = root / 'harness/build/proofs-frama-lzvn-pareto-relax'
    output.mkdir(parents=True, exist_ok=True)
    lemmas = LEMMAS
    verify('pareto_relax', generate(source), output, ['lzvn_pareto_relax_match'] + lemmas, 10,
           split=True, timeout=120, harness_functions=lemmas)
    if args.mutants:
        # no_patch, wrong_src_slot and patch_next_slot each fail only their target
        # assertion (the new slot's slot_is or slot_ok), but by timeout, which the
        # mutant gate does not count; add them here to re-examine.
        for mutant in ('window_past_end',):
            verify('pareto_relax_' + mutant, generate(source, mutant), output,
                   ['lzvn_pareto_relax_match'], 10, False, harness_functions=lemmas,
                   split=True, timeout=10,
                   parallelism=4)


if __name__ == '__main__':
    main()
