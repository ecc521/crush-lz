#!/usr/bin/env python3
"""Shipping lzvn_zopt_commit tuple commit and buffer bounds proof."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl
import re


def proof_variant(source):
    """The LZVN_OPTIMAL_PROOF prototype and its CBMC contract, without the
    shipping prototype that follows #else."""
    start = source.index('static __attribute__((noinline)) size_t lzvn_zopt_commit(')
    return source[start:source.index('\n#else\n', start)] + '\n{'


def generate(source, headers, mutant=None):
    base_h = headers['lzvn_encode_base.h']
    assert re.search(r'#define LZVN_ENCODE_MAX_DISTANCE\s*\\\s*0xffff', base_h), 'shipping distance limit changed'
    start = source.index('{\n  if (dst_size < 8)\n    return 0;\n  const int32_t n_tuples = z->n_tuples;')
    end = source.index('\n}\n\n// Entry point for the optimal levels', start)
    fn_body = source[start:end + 2]

    loop_target = '  for (int32_t t = 0; t < n_tuples; t++) {'
    assert loop_target in fn_body
    loop_replacement = r'''  /*@ loop invariant 0 <= t <= n_tuples;
      loop invariant \base_addr(q) == \base_addr(dst);
      loop invariant \base_addr(q1) == \base_addr(dst);
      loop invariant q1 == dst + dst_size - 8;
      loop invariant dst <= q <= q1;
      loop invariant start_pos <= cursor <= end_pos;
      loop assigns t, q, d_prev, cursor, dst[0 .. dst_size - 1];
      loop variant n_tuples - t;
  */
  for (int32_t t = 0; t < n_tuples; t++) {'''
    fn_body = fn_body.replace(loop_target, loop_replacement)

    # The end-of-stream marker fits: the loop leaves q < dst + dst_size - 8
    # (or q == dst with dst_size >= 8).
    eos_target = '  store8(q, 0x06);'
    assert fn_body.count(eos_target) == 1
    fn_body = fn_body.replace(eos_target, '  /*@ assert q + 8 <= dst + dst_size; */\n' + eos_target)

    count_check = 'if ((uint32_t)n_tuples > (uint32_t)z->max_tuples)\n    return 0;\n'
    assert count_check in fn_body
    fn_body = fn_body.replace(count_check, count_check + '  /*@ assert 0 <= n_tuples <= z->max_tuples; */\n', 1)

    if mutant == 'no_min_dst':
        fn_body = fn_body.replace('if (dst_size < 8)\n    return 0;', '/* dropped dst_size check */', 1)
    elif mutant == 'corrupt_store':
        fn_body = fn_body.replace('store8(q, 0x06);', 'store8(q + 1, 0x06);', 1)
    elif mutant == 'oversized_eos':
        fn_body = fn_body.replace('q += 8;', 'q += 16;', 1)
    elif mutant == 'no_room_check':
        old = 'if (L > room || M > room - L)\n      return 0;'
        assert old in fn_body
        fn_body = fn_body.replace(old, 'if (0)\n      return 0;', 1)
    elif mutant == 'no_tuple_count_check':
        old = 'if ((uint32_t)n_tuples > (uint32_t)z->max_tuples)\n    return 0;'
        assert old in fn_body
        fn_body = fn_body.replace(old, '', 1)
    elif mutant == 'no_repeat_check':
        old = 'if (M < 3 && !(M == 2 && D == d_prev && (L % 271 == 0 || L % 271 > 3)))'
        assert old in fn_body
        fn_body = fn_body.replace(old, 'if (0)', 1)
    elif mutant == 'no_distance_check':
        old = 'if (D == 0 || D > (uint32_t)LZVN_ENCODE_MAX_DISTANCE)'
        assert old in fn_body
        fn_body = fn_body.replace(old, 'if (0)', 1)

    macros = cbmc_acsl.define_macros(headers['lzvn_zopt.h'], [
        'LZVN_ZOPT_BLOCK_SIZE', 'LZVN_ZOPT_MIN_TUPLE_LEN', 'LZVN_ZOPT_MIN_MATCH_LEN',
        'LZVN_ZOPT_MIN_REPEAT_MATCH_LEN'])
    macros.update(cbmc_acsl.define_macros(base_h, ['LZVN_ZOPT_SRC_PADDING']))
    clauses = cbmc_acsl.function_clauses(proof_variant(source), 'lzvn_zopt_commit')
    # The proved contract is the CBMC contract the entry point's proof
    # replaces this function with, translated clause by clause.
    acsl_contract = '/*@ ' + '\n    '.join(cbmc_acsl.acsl(clauses, macros)) + '\n*/\n'
    acsl_contract += 'size_t lzvn_zopt_commit(const unsigned char *src, unsigned char *dst,\n' \
        '                        size_t dst_size, const lzvn_zopt_scratch *z,\n' \
        '                        int32_t start_pos, int32_t end_pos) '
    body = acsl_contract + fn_body

    header = r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
#define LZVN_ENCODE_MAX_DISTANCE 65535
''' + cbmc_acsl.proof_max_object() + r'''
typedef struct {
  int32_t max_tuples;
  int32_t n_tuples;
  uint32_t *tup_L;
  uint32_t *tup_M;
  uint32_t *tup_D;
} lzvn_zopt_scratch;

/*@ requires \valid(q + (0 .. 7));
    assigns q[0 .. 7];
*/
void store8(uint8_t *q, uint64_t v);

''' + cbmc_acsl.declaration(
        'unsigned char *emit_literal(const unsigned char *p, unsigned char *q, unsigned char *q1, size_t L)',
        cbmc_acsl.function_clauses(source, 'emit_literal')) + cbmc_acsl.declaration(
        'unsigned char *emit(const unsigned char *p, unsigned char *q, unsigned char *q1, size_t L, size_t M, size_t D, size_t D_prev)',
        cbmc_acsl.function_clauses(source, 'emit')) + r'''
'''
    return header + body


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    source = (csrc / 'lzvn_encode_base.c').read_text()
    headers = {n: (csrc / n).read_text() for n in ('lzvn_encode_base.h', 'lzvn_zopt.h')}
    output = root / 'harness/build/proofs-frama-lzvn-zopt-commit'
    output.mkdir(parents=True, exist_ok=True)
    verify('lzvn_zopt_commit', generate(source, headers), output, ['lzvn_zopt_commit'], 10, split=True)

    if args.mutants:
        verify('lzvn_zopt_commit_no_min_dst',
               generate(source, headers, mutant='no_min_dst'),
               output, ['lzvn_zopt_commit'], 10, False,
               split=False, timeout=5, parallelism=2)

        verify('lzvn_zopt_commit_corrupt_store',
               generate(source, headers, mutant='corrupt_store'),
               output, ['lzvn_zopt_commit'], 10, False,
               split=False, timeout=5, parallelism=2)

        verify('lzvn_zopt_commit_oversized_eos',
               generate(source, headers, mutant='oversized_eos'),
               output, ['lzvn_zopt_commit'], 10, False,
               split=False, timeout=5, parallelism=2)

        for mutant in ('no_room_check', 'no_tuple_count_check', 'no_repeat_check', 'no_distance_check'):
            verify('lzvn_zopt_commit_' + mutant,
                   generate(source, headers, mutant=mutant),
                   output, ['lzvn_zopt_commit'], 10, False,
                   split=False, timeout=5, parallelism=2)


if __name__ == '__main__':
    main()
