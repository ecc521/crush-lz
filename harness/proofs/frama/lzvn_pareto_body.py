#!/usr/bin/env python3
"""Shipping lzvn_pareto_run_dp_generic: spatial safety, termination, the
front invariant at the ghost slot through the forward DP, and the backtrack
reading only valid slots, from the front generalized over every slot
(ghost_generalization.py). Callees run under their proved contracts:
insert and relax_match from WP (slim insert contract checked verbatim),
the DP helpers from lzvn_dp_helpers.py, nmatch4 and load2 from their CBMC
wrapper targets, lzvn_match_op_cost from its CBMC contract."""
from pathlib import Path
import argparse
import os
import re
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import lzvn_pareto_acsl_common as acsl
import lzvn_pareto_relax as relax
import lzvn_pareto_backtrack as backtrack

G, S = relax.G, relax.S
FRONT_AT = relax.FRONT_AT
GUARD = relax.GUARD
GHOST_SLOT = relax.GHOST_SLOT


def generalized(text):
    return re.sub(r'\b' + S + r'\b', 'b', re.sub(r'\b' + G + r'\b', 'a', text))


GENERALIZER = f'''
/*@ ghost
  /@ requires {FRONT_AT};
     assigns \\nothing;
     ensures {generalized(FRONT_AT)};
  @/
  void lzvn_proof_front_all(lzvn_pareto_scratch *p, int end_pos, int a, int b) {{ }}
*/
'''

# Row offsets for a symbolic row width, cited where the body forms them.
ROW_AT = r'''
/*@ ghost
  /@ requires 0 <= x <= 65536 && 1 <= k <= 64;
     assigns \nothing;
     ensures 0 <= x*k <= 65536*k <= 4194304 && x*k + k == (x+1)*k && (x+1)*k <= 65537*k;
  @/
  void lzvn_proof_row_at(int x, int k) {
    /@ assert x*k <= 65536*k; @/
  }
*/
'''

ZOPT_TYPE = r'''
typedef struct {
  int32_t search_depth;
  int32_t cand_capacity;
  int32_t max_tuples;
  int32_t hash_bits;
  int32_t *cand_len;
  int32_t *cand_dist;
  int32_t *bt_head;
  int32_t *bt_son;
  uint16_t *cand_count;
  uint32_t *tup_L;
  uint32_t *tup_M;
  uint32_t *tup_D;
  int32_t n_tuples;
  int32_t *rev_len;
  int32_t *rev_dist;
  int32_t *rev_lit_run;
} lzvn_zopt_scratch;
'''

# memset as C defines it, at the two int32 zeroings the body makes.
MEMSET = r'''
/*@ requires v == 0 && n % 4 == 0;
    requires \valid(d + (0 .. n/4 - 1));
    assigns d[0 .. n/4 - 1];
    ensures \forall integer k; 0 <= k < n/4 ==> d[k] == 0;
*/
void proof_memset(int32_t *d, int v, size_t n);
#define memset(d, v, n) proof_memset((d), (v), (n))
'''

CS = 'z->cand_capacity'
MT = 'z->max_tuples'
SLOTS_END = '65537 * p->k_cap - 1'

BODY_CONTRACT = f'''
/*@ requires \\valid(z) && \\valid(p);
    requires 1 <= p->k_cap <= 32;
    requires 1 <= {CS} <= 64 && 0 < {MT} <= 32769;
    requires start_pos == 0 && 0 <= end_pos <= 65536;
    requires end_pos + 8 <= src_end && src_end <= 65536 + 32;
    requires \\valid_read(src + (0 .. src_end - 1));
    requires \\valid(p->count + (0 .. 65536)) && \\valid(p->worst_cost + (0 .. 65536));
    requires \\valid(p->slots + (0 .. {SLOTS_END}));
    requires \\valid_read(z->cand_count + (0 .. 65535));
    requires \\valid_read(z->cand_len + (0 .. 65536 * {CS} - 1));
    requires \\valid_read(z->cand_dist + (0 .. 65536 * {CS} - 1));
    requires \\valid(z->tup_L + (0 .. {MT} - 1)) && \\valid(z->tup_M + (0 .. {MT} - 1)) &&
             \\valid(z->tup_D + (0 .. {MT} - 1));
    requires \\valid(z->rev_len + (0 .. {MT} - 1)) && \\valid(z->rev_dist + (0 .. {MT} - 1)) &&
             \\valid(z->rev_lit_run + (0 .. {MT} - 1));
    requires \\separated(p, z, p->count + (0 .. 65536), p->worst_cost + (0 .. 65536),
                        p->slots + (0 .. {SLOTS_END}),
                        z->cand_len + (0 .. 65536 * {CS} - 1),
                        z->cand_dist + (0 .. 65536 * {CS} - 1),
                        z->rev_len + (0 .. {MT} - 1), z->rev_dist + (0 .. {MT} - 1),
                        z->rev_lit_run + (0 .. {MT} - 1));
    requires \\separated(z->tup_L + (0 .. {MT} - 1), z->tup_M + (0 .. {MT} - 1),
                        z->tup_D + (0 .. {MT} - 1), z, p->count + (0 .. 65536),
                        p->slots + (0 .. {SLOTS_END}), z->rev_len + (0 .. {MT} - 1),
                        z->rev_dist + (0 .. {MT} - 1), z->rev_lit_run + (0 .. {MT} - 1));
    requires \\forall integer x; 0 <= x < end_pos ==> z->cand_count[x] <= {CS};
    requires \\forall integer x, k; 0 <= x < end_pos && 0 <= k < z->cand_count[x] ==>
               0 <= z->cand_len[x * {CS} + k] <= 65536;
    assigns z->n_tuples, p->count[0 .. end_pos], p->worst_cost[0 .. end_pos],
            p->slots[0 .. (end_pos + 1) * p->k_cap - 1],
            z->tup_L[0 .. {MT} - 1], z->tup_M[0 .. {MT} - 1], z->tup_D[0 .. {MT} - 1],
            z->rev_len[0 .. {MT} - 1], z->rev_dist[0 .. {MT} - 1],
            z->rev_lit_run[0 .. {MT} - 1];
    ensures \\result == 0 || \\result == 1;
    ensures \\result == 1 ==> 0 <= z->n_tuples <= {MT};
*/
'''

KEEP_P = ('p->k_cap == \\at(p->k_cap, Pre) && p->slots == \\at(p->slots, Pre) && '
          'p->count == \\at(p->count, Pre) && p->worst_cost == \\at(p->worst_cost, Pre)')
KEEP_Z = ('z->cand_capacity == \\at(z->cand_capacity, Pre) && z->max_tuples == \\at(z->max_tuples, Pre)')
CANDS = ('\\forall integer x, k; 0 <= x < end_pos && 0 <= k < z->cand_count[x] ==> '
         '0 <= z->cand_len[x * cstride + k] <= 65536')
COUNTS = '\\forall integer x; 0 <= x <= end_pos ==> 0 <= p->count[x] <= p->k_cap'
GROW = '\\forall integer x; 0 <= x <= 65536 ==> \\at(p->count[x], {}) <= p->count[x]'
DP_ASSIGNS = ('p->count[0 .. end_pos], p->worst_cost[0 .. end_pos], '
              'p->slots[0 .. (end_pos + 1) * \\at(p->k_cap, Pre) - 1]')
ROW_ASSIGNS = ('p->count[i+1 .. end_pos], p->worst_cost[i+1 .. end_pos], '
               'p->slots[(i+1) * \\at(p->k_cap, Pre) .. (end_pos + 1) * \\at(p->k_cap, Pre) - 1]')
REP = 'rep_cache.dist[0 .. 15], rep_cache.capped[0 .. 15], rep_cache.end[0 .. 15]'

INIT_LOOP = '''  /*@ loop invariant 0 <= pos <= end_pos + 1;
      loop invariant \\forall integer x; 0 <= x <= end_pos ==> p->count[x] == 0;
      loop assigns pos, p->worst_cost[0 .. end_pos];
      loop variant end_pos + 1 - pos;
  */
'''

OUTER = f'''  /*@ loop invariant 0 <= i <= end_pos;
      loop invariant {KEEP_P};
      loop invariant k_cap == p->k_cap && cstride == \\at({CS}, Pre);
      loop invariant {CANDS};
      loop invariant {COUNTS};
      loop invariant {FRONT_AT};
      loop invariant rep_cache_ok(&rep_cache, end_pos);
      loop assigns i, {REP}, {DP_ASSIGNS};
      loop variant end_pos - i;
  */
'''

STATE_LOOP = f'''    /*@ loop invariant 0 <= s_idx <= n_states;
        loop invariant {KEEP_P};
        loop invariant 1 <= n_states == p->count[i] <= p->k_cap;
        loop invariant s_curr == p->slots + i * p->k_cap;
        loop invariant {COUNTS};
        loop invariant {FRONT_AT};
        loop invariant rep_cache_ok(&rep_cache, end_pos);
        loop assigns s_idx, {REP}, {ROW_ASSIGNS};
        loop variant n_states - s_idx;
    */
'''

AFTER_RELAX = f'''
            /*@ assert {KEEP_P}; */
            /*@ assert {CANDS}; */
            /*@ assert n_states == p->count[i] && s_curr == p->slots + i * p->k_cap; */
            /*@ assert {COUNTS}; */
            /*@ assert {FRONT_AT}; */
            /*@ assert rep_cache_ok(&rep_cache, end_pos); */
'''

# After the literal insert at i+1: p's fields, then the front at the ghost.
AFTER_LITERAL = f'''
      /*@ assert {KEEP_P}; */
      /*@ assert n_states == p->count[i] && s_curr == p->slots + i * p->k_cap; */
      /*@ assert {COUNTS}; */
      /*@ assert {CANDS}; */
      /*@ assert rep_cache_ok(&rep_cache, end_pos); */
      /*@ assert {G} == i+1 || {GUARD} || slot_same{{LA,Here}}({GHOST_SLOT}); */
      /*@ assert {G} != i+1 || {GUARD} || {S} >= p->count[i+1] ||
            slot_is({GHOST_SLOT}, new_cost, new_run_len, st_last_dist, 0, 0, -1,
                    \\at(s_curr[s_idx].run_start_pos, LA), \\at(s_curr[s_idx].run_start_slot, LA)) ||
            ({S} < \\at(p->count[i+1], LA) && slot_same{{LA,Here}}({GHOST_SLOT})); */
      /*@ assert {G} != i+1 || {GUARD} || {S} >= p->count[i+1] || slot_ok(p, i+1, {GHOST_SLOT}) ||
            ({S} < \\at(p->count[i+1], LA) && slot_same{{LA,Here}}({GHOST_SLOT})); */
      /*@ assert {G} < 0 || {G} > end_pos || {S} < 0 || {S} >= \\at(p->count[{G}], LA) ||
            slot_ok{{LA}}(p, {G}, {GHOST_SLOT}); */
      /*@ assert {G} < 0 || {G} > end_pos || {S} < 0 || {S} >= \\at(p->count[{G}], LA) ||
            !slot_same{{LA,Here}}({GHOST_SLOT}) || slot_ok(p, {G}, {GHOST_SLOT}); */
      /*@ assert {FRONT_AT}; */
'''

STATE_TOP = '''      /*@ ghost lzvn_proof_front_all(p, end_pos, i, s_idx); */
      /*@ assert slot_ok(p, i, p->slots + i*p->k_cap + s_idx); */
'''

CAND_LOOP = f'''    /*@ loop invariant 0 <= k <= cnt <= cstride;
        loop invariant {CANDS};
        loop invariant rep_cache_ok(&rep_cache, end_pos);
        loop invariant {KEEP_P};
        loop invariant 1 <= n_states == p->count[i] <= p->k_cap;
        loop invariant s_curr == p->slots + i * p->k_cap;
        loop invariant lens == z->cand_len + i * cstride && dists == z->cand_dist + i * cstride;
        loop invariant {COUNTS};
        loop invariant {FRONT_AT};
        loop assigns k, {ROW_ASSIGNS};
        loop variant cnt - k;
    */
'''

M_LOOP = f'''      /*@ loop invariant 3 <= m_lo <= m && m <= length + 1 && length <= 65536;
          loop invariant {CANDS};
          loop invariant rep_cache_ok(&rep_cache, end_pos);
          loop invariant {KEEP_P};
          loop invariant 1 <= n_states == p->count[i] <= p->k_cap;
          loop invariant s_curr == p->slots + i * p->k_cap;
          loop invariant {COUNTS};
          loop invariant {FRONT_AT};
          loop assigns m, {ROW_ASSIGNS};
          loop variant length - m;
      */
'''

BEST_LOOP = f'''        /*@ loop invariant 0 <= s <= n_states;
            loop invariant s == 0 ==> best_cost == 2147483647 && best_s == 0;
            loop invariant s > 0 ==> 0 <= best_s < s && 0 <= best_cost <= 8*j;
            loop assigns s, best_s, best_cost;
            loop variant n_states - s;
        */
'''

BEST_TOP = '''          /*@ ghost lzvn_proof_front_all(p, end_pos, i, s); */
          /*@ assert slot_ok(p, i, p->slots + i*p->k_cap + s); */
'''

def candidate_asserts():
    """relax's insert and patch steps, for the candidate insert's names."""
    def rename(text):
        text = re.sub(r'(?<![.>])\bcost\b', 'best_cost', text)
        return re.sub(r'(?<![.>])\bsrc_slot\b', 'best_s', text)
    return rename(relax.BEFORE), rename(relax.AFTER_INSERT), rename(relax.AFTER_PATCH)


CANDIDATE_PATCH = '''        if (idx >= 0)
          p->slots[(size_t)j * (size_t)k_cap + (size_t)idx].run_start_slot = idx;
'''
CANDIDATE_STORE = (
    '        /*@ assert (size_t)j == j && (size_t)k_cap == p->k_cap; */\n'
    '        /*@ assert idx >= 0 ==> (size_t)j * (size_t)k_cap + (size_t)idx == j*p->k_cap + idx; */\n')


def sub(text, old, new, count=1):
    assert text.count(old) == count, (old, text.count(old))
    return text.replace(old, new)


def generic_body(source, mutant=None):
    start = source.index('static int lzvn_pareto_run_dp_generic(')
    end = source.index('\n}\n', start) + 3
    body = source[start:end]
    for line, x, k in (('    lzvn_pareto_slot *s_curr = p->slots', 'i', 'k_cap'),
                       ('    const int32_t *lens = z->cand_len', 'i', 'cstride'),
                       ):
        indent = line[:len(line) - len(line.lstrip())]
        cast = (f'{indent}/*@ assert (size_t){x} == {x} && (size_t){k} == {k}; */\n'
                f'{indent}/*@ assert (size_t){x} * (size_t){k} == {x}*{k}; */\n')
        body = sub(body, line, f'{indent}/*@ ghost lzvn_proof_row_at({x}, {k}); */\n' + cast + line)
    lens_line = '    const int32_t *lens = z->cand_len'
    body = sub(body, lens_line, '    /*@ ghost lzvn_proof_row_at(i+1, cstride); */\n'
               '    /*@ assert i*cstride + cstride <= 65536*cstride; */\n' + lens_line)
    body = sub(body, '  for (int32_t pos = start_pos; pos <= end_pos; pos++)',
               INIT_LOOP + '  for (int32_t pos = start_pos; pos <= end_pos; pos++)')
    body = sub(body, '  for (int32_t i = start_pos; i < end_pos; i++) {',
               OUTER + '  for (int32_t i = start_pos; i < end_pos; i++) {')
    body = sub(body, '    for (int32_t s_idx = 0; s_idx < n_states; s_idx++) {\n',
               STATE_LOOP + '    for (int32_t s_idx = 0; s_idx < n_states; s_idx++) {\n' + STATE_TOP)
    body = sub(body, '      int32_t new_run_len = st_run_len + 1;\n',
               '      int32_t new_run_len = st_run_len + 1;\n'
               '      /*@ ghost lzvn_proof_lit_step(st_run_len); */\n')
    lit = '''                         s_curr[s_idx].run_start_slot);\n'''
    body = sub(body, lit, lit + AFTER_LITERAL)
    ext = '                m_end = (lzvn_offset)i + (lzvn_offset)ext;\n'
    body = sub(body, ext, ext + AFTER_RELAX)
    relax_call = '                                      s_idx, M, (int32_t)st_last_dist, repeat_min);\n'
    body = sub(body, relax_call, relax_call + AFTER_RELAX)
    body = sub(body, '      lzvn_pareto_insert(p, i + 1,', '      /*@ ghost lzvn_proof_rows_within(i, i+1, end_pos, p->k_cap); */\n'
               '      /*@ assert 0 <= new_cost <= 8*(i+1); */\n'
               '      /*@ assert s_curr[s_idx].run_start_pos == (i+1) - new_run_len && 0 <= s_curr[s_idx].run_start_pos; */\n'
               '      /*@ assert 0 <= s_curr[s_idx].run_start_slot < p->count[s_curr[s_idx].run_start_pos]; */\n'
               '      /*@ ghost LA: ; */\n      lzvn_pareto_insert(p, i + 1,')
    body = sub(body, '    for (uint16_t k = 0; k < cnt; k++) {', CAND_LOOP + '    for (uint16_t k = 0; k < cnt; k++) {')
    body = sub(body, '      for (int32_t m = m_lo; m <= length; m++) {',
               M_LOOP + '      for (int32_t m = m_lo; m <= length; m++) {')
    body = sub(body, '        for (int32_t s = 0; s < n_states; s++) {\n',
               BEST_LOOP + '        for (int32_t s = 0; s < n_states; s++) {\n' + BEST_TOP)
    before, after_insert, after_patch = candidate_asserts()
    skip = '        if (best_cost >= p->worst_cost[j])\n          continue;\n'
    body = sub(body, skip, skip + before + '\n')
    call = '        int32_t idx = lzvn_pareto_insert(p, j, best_cost, 0, dist, m, dist, best_s, j, -1);\n'
    body = sub(body, call, call + after_insert + f'\n    /*@ assert {CANDS}; */\n    /*@ assert rep_cache_ok(&rep_cache, end_pos); */\n')
    body = sub(body, CANDIDATE_PATCH, CANDIDATE_STORE + CANDIDATE_PATCH + after_patch +
               f'\n    /*@ assert {CANDS}; */\n    /*@ assert rep_cache_ok(&rep_cache, end_pos); */\n')
    if mutant == 'window_past_end':
        body = sub(body, '        if (j > end_pos)\n          break;\n', '        if (j > end_pos + 1)\n          break;\n')
    return BODY_CONTRACT + body


def generate(source, mutant=None):
    import lzvn_dp_helpers
    rep_type = lzvn_dp_helpers.extract(source, '#ifndef LZVN_ZOPT_REP_EXTEND_CAP', '} lzvn_rep_cache;')
    relax_decl = (relax.CONTRACT.replace('front_at(p, end_pos)', FRONT_AT) +
                  'void lzvn_pareto_relax_match(lzvn_pareto_scratch *p, int32_t i, int32_t end_pos,\n'
                  '    int32_t base_cost, int32_t tail, int32_t last_dist, int32_t src_slot,\n'
                  '    int32_t length, int32_t dist, int32_t min_len);\n')
    insert_decl = relax.slim_insert_contract() + '''
int32_t lzvn_pareto_insert(lzvn_pareto_scratch *p, int32_t pos,
                           int32_t cost, int32_t run_len,
                           int32_t last_dist, int32_t via_len,
                           int32_t via_dist, int32_t src_slot,
                           int32_t run_start_pos,
                           int32_t run_start_slot);
'''
    return ('\n#include <stdint.h>\n#include <stddef.h>\n'
            'typedef int64_t lzvn_offset;\n'
            '#define INT32_MAX 2147483647\n'
            '#define LZVN_ZOPT_SUBLEN_WINDOW 2\n#define LZVN_ZOPT_BLOCK_SIZE 65536\n'
            '#define LZVN_ZOPT_MIN_MATCH_LEN 3\n#define LZVN_ZOPT_MIN_REPEAT_MATCH_LEN 2\n'
            '#define LZVN_ZOPT_MATCH_EXTEND_MARGIN 16\n' +
            acsl.TYPES + ZOPT_TYPE + rep_type + '\n' + acsl.GHOSTS + acsl.PREDICATES +
            acsl.ROW_APART + ROW_AT + relax.ROWS_WITHIN + relax.FRONT + acsl.LIT_COST + acsl.LIT_STEP + acsl.REP_CACHE_OK + MEMSET +
            acsl.callee_declarations() +
            acsl.LIT_COST_CONTRACT + '\nint32_t lzvn_literal_prefix_cost(int32_t L, int32_t *tail_out);\n' +
            acsl.REP_EXTEND_CONTRACT + '\nuint32_t lzvn_rep_extend(lzvn_rep_cache *c, const unsigned char *src,'
            ' lzvn_offset i, int32_t dist, uint32_t max_len);\n' +
            backtrack.CONTRACT + 'int lzvn_pareto_backtrack(lzvn_zopt_scratch *z, lzvn_pareto_scratch *p,'
            ' int32_t start_pos, int32_t end_pos);\n' +
            insert_decl + relax.cost_declaration(source) + relax_decl + GENERALIZER +
            generic_body(source, mutant))


LEMMAS = ['lzvn_proof_lit_step', 'lzvn_proof_row_at', 'lzvn_proof_rows_within', 'lzvn_proof_row_apart']
PROVED = ['lzvn_pareto_run_dp_generic'] + LEMMAS


def ghost_family(root):
    source = (root / 'crates/crushlzfse/csrc/lzvn_encode_base.c').read_text()
    return [('pareto_generic', generate(source), PROVED)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    source = (csrc / 'lzvn_encode_base.c').read_text()
    zopt = (csrc / 'lzvn_zopt.h').read_text()
    for name, value in (('LZVN_ZOPT_SUBLEN_WINDOW', 2), ('LZVN_ZOPT_BLOCK_SIZE', 65536),
                        ('LZVN_ZOPT_MIN_MATCH_LEN', 3), ('LZVN_ZOPT_MIN_REPEAT_MATCH_LEN', 2),
                        ('LZVN_ZOPT_MAX_STORE_LIMIT', 64)):
        assert re.search(r'#define %s %d\b' % (name, value), zopt), name
    assert '#define LZVN_ZOPT_MATCH_EXTEND_MARGIN 16\n' in source
    output = root / 'harness/build/proofs-frama-lzvn-pareto-body'
    output.mkdir(parents=True, exist_ok=True)
    verify('pareto_generic', generate(source), output, PROVED, 10, split=True,
           timeout=int(os.environ.get('LZVN_BODY_TIMEOUT', 120)),
           harness_functions=LEMMAS)
    if args.mutants:
        for mutant in ('window_past_end',):
            verify('pareto_generic_' + mutant, generate(source, mutant), output, PROVED, 10,
                   False, harness_functions=LEMMAS, split=True, timeout=120, parallelism=4)


if __name__ == '__main__':
    main()
