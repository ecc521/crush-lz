#!/usr/bin/env python3
"""Memory safety, result slot and frame of the shipping LZVN Pareto row insertion."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl
import lzvn_pareto_acsl_common as acsl
import re

FIELDS = ('cost', 'run_len', 'last_dist', 'via_len', 'via_dist', 'src_slot',
          'run_start_pos', 'run_start_slot')


PROVED = ['lzvn_pareto_insert', 'proof_pareto_insert_cbmc_contract', 'lzvn_proof_row_apart']


def frame(base, bound, skip):
    """One assert per field: row slots other than `skip` keep their Pre values."""
    out = []
    for f in FIELDS:
        cond = '0 <= t < %s' % bound + (' && t != %s' % skip if skip else '')
        out.append('/*@ assert \\forall integer t; %s ==> \\let q = %s + t; q->%s == \\at(q->%s, Pre); */'
                   % (cond, base, f, f))
    return ' '.join(out)


def ghost_kept(skip):
    """The row frame at the ghost slot: first as slot_same, then field by
    field as the CBMC contract states it, so the bridge meets the same terms."""
    guard = ('lzvn_proof_front_slot < 0 || lzvn_proof_front_slot >= p->k_cap ||'
             ' lzvn_proof_front_slot == %s' % skip)
    q = 'p->slots[pos*p->k_cap + lzvn_proof_front_slot]'
    pre = ' && '.join('%s.%s == \\at(%s.%s, Pre)' % (q, f, q, f) for f in FIELDS)
    return (' /*@ assert %s || slot_same{Pre,Here}(p->slots + pos*p->k_cap + lzvn_proof_front_slot); */'
            ' /*@ assert %s || (%s); */ ' % (guard, guard, pre))


# The contract's flat-index frame for other rows, asserted here so the ghost
# slot's frame is one instantiation of it. run_start_slot, the last field
# written, goes first.
_CROSS = [' /*@ assert %s */' % ' '.join(c[len('ensures '):].split())
          .replace('\\old(q->', '\\at(q->').replace(');', ', Pre);', 1)
          for c in re.split(r'\n    (?=ensures)', acsl.INSERT_CONTRACT.strip()[:-2])
          if c.startswith('ensures \\forall integer a;')]
CROSS_ROW = ''.join(sorted(_CROSS, key=lambda a: 'run_start_slot ==' not in a))
# The ghost slot in another row lies outside the row insert writes.
GHOST_OTHER_ROW = (
    CROSS_ROW +
    ' /*@ ghost lzvn_proof_row_apart(pos, p->k_cap); */'
    ' /*@ assert lzvn_proof_front_pos == pos || lzvn_proof_front_pos < 0 ||'
    ' lzvn_proof_front_pos > 65536 || lzvn_proof_front_slot < 0 ||'
    ' lzvn_proof_front_slot >= p->k_cap ||'
    ' slot_same{Pre,Here}(p->slots + lzvn_proof_front_pos*p->k_cap + lzvn_proof_front_slot); */ ')


def proof_variant(source):
    """The LZVN_OPTIMAL_PROOF prototype and its CBMC contract, without the
    shipping prototype that follows #else."""
    start = source.index('static __attribute__((noinline)) int32_t lzvn_pareto_insert(')
    return source[start:source.index('\n#else\n', start)] + '\n{'


def generate(source, header):
    start = source.index('static int32_t lzvn_pareto_insert(')
    end = source.index('// Repeat-match ends already measured', start)
    body = source[start:end]
    prototype = body[:body.index('\n#endif\n{')].replace('static ', '', 1)
    assert body.count('\n#endif\n{') == 1
    body = body.replace('\n#endif\n{', ' {', 1)
    row = '  lzvn_pareto_slot *slots = p->slots + (size_t)pos * (size_t)k_cap;'
    assert body.count(row) == 1
    body = body.replace(row, row + r'''
  /*@ assert \valid(slots + (0 .. k_cap-1)); */
  /*@ assert slots == p->slots + pos*p->k_cap; */
  /*@ assert 0 <= pos*p->k_cap && pos*p->k_cap + p->k_cap <= 65537*p->k_cap; */
  /*@ assert \separated(slots + (0 .. k_cap-1), p->count + (0 .. 65536), p->worst_cost + (0 .. 65536), p); */''', 1)
    body = body.replace('  for (int32_t s = 0; s < cnt; s++) {', r'''
  /*@ loop invariant 0 <= s <= cnt;
      loop invariant p->count[pos] == cnt;
      loop assigns s;
      loop variant cnt - s;
  */
  for (int32_t s = 0; s < cnt; s++) {''', 1)
    body = body.replace('for (int32_t w = 1; w < k_cap; w++)', r'''/*@ loop invariant 1 <= w <= k_cap;
              loop assigns w,wc;
              loop variant k_cap-w;
          */
          for (int32_t w = 1; w < k_cap; w++)''')
    body = body.replace('  for (int32_t s = 1; s < cnt; s++) {', r'''
  /*@ loop invariant 1 <= s <= cnt;
      loop invariant 0 <= worst < cnt;
      loop assigns s,worst,worst_cost;
      loop variant cnt-s;
  */
  for (int32_t s = 1; s < cnt; s++) {''', 1)
    body = body.replace('static int32_t lzvn_pareto_insert(',
                        acsl.INSERT_CONTRACT + '\nstatic int32_t lzvn_pareto_insert(', 1)
    for idx, n in (('s', 2), ('worst', 1)):
        w = 'slots[%s].run_start_slot = run_start_slot;' % idx
        assert body.count(w) == n, idx
        body = body.replace(w, w + (
            ' /*@ assert slot_is(slots + %s, cost, run_len, last_dist, via_len, via_dist,'
            ' src_slot, run_start_pos, run_start_slot); */ ' % idx) + frame('slots', 'k_cap', idx))
    for ret in ('        return s;', '    return s;\n  }', '    return worst;'):
        idx = 'worst' if 'worst' in ret else 's'
        assert body.count(ret) >= 1, ret
        post = (frame('slots', 'k_cap', idx) + ' /*@ assert slots == p->slots + pos*p->k_cap; */ ' +
                frame('p->slots + pos*p->k_cap', 'p->k_cap', idx) +
                ghost_kept(idx) + GHOST_OTHER_ROW)
        body = body.replace(ret, ret.replace('return', post + 'return', 1), 1)
    macros = cbmc_acsl.define_macros(header, ['LZVN_PARETO_ROWS', 'LZVN_PARETO_SLOT',
                                              'LZVN_PARETO_SLOT_IS', 'LZVN_PARETO_SLOT_KEPT'])
    params = re.findall(r'(\w+)\s*(?:,|\)$)', prototype)
    call = 'return lzvn_pareto_insert(%s);' % ', '.join(params)
    return ('\n#include <stdint.h>\n#include <stddef.h>\n'
            '#define LZVN_ZOPT_BLOCK_SIZE 65536\n#define LZVN_PARETO_MAX_K 32\n' + acsl.TYPES +
            acsl.GHOSTS + acsl.PREDICATES + acsl.ROW_APART + body + cbmc_acsl.bridge(
                'proof_pareto_insert_cbmc_contract',
                prototype.replace('lzvn_pareto_insert(', 'proof_pareto_insert_cbmc_contract(', 1),
                call, cbmc_acsl.function_clauses(proof_variant(source), 'lzvn_pareto_insert'), macros))


def ghost_family(root):
    csrc = root / 'crates/crushlzfse/csrc'
    return [('pareto_insert', generate((csrc / 'lzvn_encode_base.c').read_text(),
                                       (csrc / 'lzvn_encode_base.h').read_text()), PROVED)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    source = (csrc / 'lzvn_encode_base.c').read_text()
    header = (csrc / 'lzvn_encode_base.h').read_text()
    assert re.search(r'#define LZVN_ZOPT_BLOCK_SIZE 65536\b', (csrc / 'lzvn_zopt.h').read_text())
    assert re.search(r'#define LZVN_PARETO_MAX_K 32\b', (csrc / 'lzvn_zopt_pareto.h').read_text())
    output = root / 'harness/build/proofs-frama-lzvn-pareto-insert'
    output.mkdir(parents=True, exist_ok=True)
    verify('pareto_insert', generate(source, header), output, PROVED, 20,
           split=True, timeout=120,
           harness_functions=['proof_pareto_insert_cbmc_contract', 'lzvn_proof_row_apart'])
    if args.mutants:
        old = 'p->slots + (size_t)pos * (size_t)k_cap;'
        generated = generate(source, header)
        assert generated.count(old) == 1
        verify('pareto_row_shift', generated.replace(old,
               'p->slots + (size_t)pos * (size_t)k_cap + 1;'),
               output, ['lzvn_pareto_insert'], 20, False,
               split=True, timeout=3, parallelism=2)


if __name__ == '__main__':
    main()
