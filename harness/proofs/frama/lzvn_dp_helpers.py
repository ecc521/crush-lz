#!/usr/bin/env python3
"""Shipping lzvn_literal_prefix_cost and lzvn_rep_extend meet the contracts
the Pareto DP bodies call them under (lzvn_pareto_acsl_common.py), and the
literal step lemma bounds the cost of extending a literal run by one byte.
match_extend is called under its CBMC contract (target lzvn_match_extend)."""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl
import lzvn_pareto_acsl_common as acsl


def extract(source, start, end):
    a = source.index(start)
    return source[a:source.index(end, a) + len(end)]


def match_extend_declaration(header):
    clauses = cbmc_acsl.function_clauses(header, 'match_extend')
    return cbmc_acsl.declaration(
        'uint32_t match_extend(const uint8_t *a, const uint8_t *b, uint32_t length, '
        'uint32_t max_length)', clauses, {'UINT32_MAX': (None, '4294967295')})


def shift28_lemma():
    """x >> 28 == x / 2^28, by halving steps from WP's lsr_1 and lsr_add axioms.
    Qed drops a direct slot < 16 hypothesis as trivially true, and the provers
    cannot bound lsr on their own, so the hash index needs this form."""
    steps = ['    /@ assert (x >> 1) == x / 2; @/']
    for k in range(1, 28):
        steps += [f'    /@ assert (x >> {k + 1}) == (x >> {k}) >> 1; @/',
                  f'    /@ assert (x >> {k + 1}) == (x / {2 ** k}) / 2; @/',
                  f'    /@ assert (x >> {k + 1}) == x / {2 ** (k + 1)}; @/']
    return ('/*@ ghost\n  /@ assigns \\nothing;\n     ensures (x >> 28) == x / 268435456; @/\n'
            '  void lzvn_proof_shift28(uint32_t x) {\n' + '\n'.join(steps) + '\n  }\n*/\n')


def generate(source, header, mutant=None):
    lit = extract(source, 'static inline int32_t lzvn_literal_prefix_cost(', '\n}\n')
    cache = extract(source, '#ifndef LZVN_ZOPT_REP_EXTEND_CAP', '} lzvn_rep_cache;')
    rep = extract(source, 'static inline uint32_t lzvn_rep_extend(', '\n}\n')
    if mutant == 'cache_hit_unchecked':
        old = 'if (c->dist[slot] == dist && c->end[slot] > i) {'
        assert rep.count(old) == 1
        rep = rep.replace(old, 'if (c->dist[slot] == dist) {')
    if mutant == 'tail_four':
        old = '    if (L <= 3) {'
        assert lit.count(old) == 1
        lit = lit.replace(old, '    if (L <= 4) {')
    hash_line = '  uint32_t slot = ((uint32_t)dist * 2654435761u) >> (32 - LZVN_REP_CACHE_BITS);\n'
    assert rep.count(hash_line) == 1
    rep = rep.replace(hash_line, '  /*@ ghost lzvn_proof_shift28((uint32_t)dist * 2654435761u); */\n' + hash_line)
    lit = lit.replace('static inline int32_t lzvn_literal_prefix_cost(',
                      acsl.LIT_COST_CONTRACT + '\nint32_t lzvn_literal_prefix_cost(', 1)
    rep = rep.replace('static inline uint32_t lzvn_rep_extend(',
                      acsl.REP_EXTEND_CONTRACT + '\nuint32_t lzvn_rep_extend(', 1)
    return ('\n#include <stdint.h>\n#include <stddef.h>\ntypedef int64_t lzvn_offset;\n' +
            cache + '\n' + acsl.LIT_COST + acsl.LIT_STEP + acsl.REP_CACHE_OK +
            match_extend_declaration(header) + shift28_lemma() + lit + rep)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    source = (csrc / 'lzvn_encode_base.c').read_text()
    header = (csrc / 'lzfse_internal.h').read_text()
    output = root / 'harness/build/proofs-frama-lzvn-dp-helpers'
    output.mkdir(parents=True, exist_ok=True)
    functions = ['lzvn_literal_prefix_cost', 'lzvn_rep_extend', 'lzvn_proof_lit_step',
                 'lzvn_proof_shift28']
    lemmas = ['lzvn_proof_lit_step', 'lzvn_proof_shift28']
    verify('dp_helpers', generate(source, header), output, functions, 10, split=True,
           timeout=60, harness_functions=lemmas)
    if args.mutants:
        for mutant in ('cache_hit_unchecked', 'tail_four'):
            verify('dp_helpers_' + mutant, generate(source, header, mutant), output,
                   functions, 10, False, harness_functions=lemmas,
                   split=True, timeout=10)


if __name__ == '__main__':
    main()
