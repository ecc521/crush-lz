#!/usr/bin/env python3
"""Inventory registered proof boundaries without treating registration as success.

The JSON records explicit contract enforcement, replacement dependencies and
harness assumptions. A contract counts as enforced only when its target has
a complete passing log (verification and every reachability witness) in the
pinned replay, results-*.json, taken on the current proof tree. Absence of
an enforcing target is an audit obligation, even when a separate harness
executes the function body.
"""
import json
from pathlib import Path
import re
import shlex
import sys

# Targets whose passing logs check a reduced proof configuration rather than
# the shipping code. Their contracts are not counted as enforced.
LEGACY_TARGETS = {
    'lzvn_decode': 'HAVE_LABELS_AS_VALUES=0 portable switch, which ships only without '
                   'labels-as-values (MSVC). Shipping computed-goto body: '
                   'frama/lzvn_decode_native.py, which also proves the CBMC contract',
}

# Targets removed from run.sh because another proof replaced them.
SUPERSEDED = {
    'lzfse_decode_literals': 'Reduced LZFSE_PROOF configuration (64-state tables, no bulk loop). '
                             'The wrapper is enforced by lzfse_wrap_literals and lzfse_dispatch_literals; '
                             'the shipping loop by frama/lzfse_literals_native.py',
    'lzfse_decode_lmd': 'Reduced LZFSE_PROOF configuration (reduced tables and block limits). '
                        'The wrapper is enforced by lzfse_wrap_lmd and lzfse_dispatch_lmd; '
                        'the shipping loop by frama/lzfse_lmd_native.py',
    'lzfse_check_block_header_v1': 'Reduced LZFSE_PROOF block limits; lzfse_check_block_header_v1_exact '
                                   'proves the shipping body',
    'lzfse_declared_len_short': 'Fixed short-input scenario, unwound once; lzfse_declared_len covers '
                                'short sources and carries its mutant',
    'lzfse_decode_v1': 'Reduced LZFSE_PROOF configuration; lzfse_decode_v1_exact proves the '
                       'shipping body and carries its mutant',
    'emit_literal_tail': 'narrowed harness (L <= 15) removed; frama/lzvn_literal.py proves the shipping body '
                         'and, through its bridge, the CBMC contract on the full domain',
    'emit_match_tail': 'narrowed harness (L <= 3, M <= 10 - 2L) removed; frama/lzvn_match.py proves the '
                       'shipping body and, through its bridge, the CBMC contract on the full domain',
    'lzvn_decode_threaded': 'CBMC on the computed-goto body exceeds memory in propositional '
                            'reduction (48 GiB full; 4-12 GiB for a single postcondition, with '
                            'or without array UFs, local state, object-bits 9, one opcode class, '
                            'or switch dispatch). Replaced by frama/lzvn_decode_native.py: the '
                            'shipping body plus a WP lemma that its contract implies '
                            'LZVN_DECODE_CONTRACT',
    'lz4_encode_core': 'CBMC on the multi-block framing loop with loop contracts exceeds memory '
                       'in propositional reduction (32+ GiB). Replaced by frama/lz4_frame.py '
                       '(shipping framing loop: 738/738 goals, 3/3 mutants rejected) and '
                       'lz4_encode_allocation (allocation, scratch alignment, and encode contract: '
                       '8/8 reachability witnessed, short-scratch mutant caught).',
    'emit': 'LZVN_FAST_COPY configuration (runs capped at 800, copies and stores asserted '
            'without writes), removed with that configuration. Shipping body and the CBMC '
            'contract: frama/lzvn_match.py (bridged).',
    'lzvn_encode_greedy_wide': 'Proved a proof-only call of the generic width body in place of '
                               'the shipping width dispatch; removed with that shortcut. '
                               'lzvn_encode_greedy_wide_native checks the shipping dispatch.',
    'emit_literal': 'LZVN_FAST_COPY configuration, removed with it. Shipping body and the CBMC '
                    'contract: frama/lzvn_literal.py (bridged).',
    'lzvn_zopt_build_candidates': 'CBMC on the binary tree candidate search exceeds memory in '
                                  'propositional reduction. Replaced by frama/lzvn_zopt_build_candidates.py '
                                  '(shipping candidate search loop: 889/889 goals proved, 3/3 mutants rejected).',
    'lzfse_zopt_build_candidates': 'CBMC on the binary tree candidate search exceeds memory in '
                                   'propositional reduction. Replaced by frama/lzfse_zopt_build_candidates.py '
                                   '(shipping candidate search loop: 637/637 goals proved, 3/3 mutants rejected).',
}

# Contracts declared only for a dispatcher harness. No target enforces them;
# their write frames are supersets and their ensures clauses are assumptions.
UNENFORCED_DISPATCH = {}

# Registered targets that are trials, not evidence, even if they pass.
OPEN_TARGETS = {
    'emit_literal_exact': 'does not complete within 48 GiB; the contract is enforced by '
                          'frama/lzvn_literal.py (bridged)',
    'crushlzbitmap_encode_buffer': 'killed in propositional reduction at 12 and 15 GiB (the zbm_compress_generic '
                                   'loop contract, checked per strategy by zbm_compress_loop_row and _fast; '
                                   'crushlzbitmap_encode_chunk, which shares everything else, passes)',
}

# Passing targets whose replaced callees use proof-interface contracts rather
# than the registered ones. Evidence only once those interfaces are enforced.
INTERFACE_DEPENDENT = {}

TRUSTED = {
    'proof_memcpy': 'C memcpy range, separation and write-frame model',
    'proof_memmove': 'C memmove range and write-frame model; overlap allowed',
    'proof_memset': 'C memset range and write-frame model',
    'proof_clz': '__builtin_clz at the three LZFSE state counts 64, 256 and 1024 (frama/fse_normalize_freq.py)',
    'LZ4_compress_fast_extState': 'Excluded upstream LZ4 implementation',
    'LZ4_compress_HC_extStateHC': 'Excluded upstream LZ4 implementation',
}

EXTERNAL_PROOFS = {
    'emit_literal': ('lzvn_literal.py', 'production body and matching progress/frame contract; lzvn_store2 and lzvn_copy8 close footprint dependencies'),
    'emit': ('lzvn_match.py', 'production body, arbitrary run lengths and progress/frame guarantees; store2/store4/load4 and copy64 footprint dependencies are enforced separately'),
    'lzvn_encode_greedy_wide': ('lzvn_greedy_loop.py', 'shipping loop and seven native width specializations (1356/1356 goals, progress mutant rejected); calls the translated CBMC lzvn_greedy_wide_step contract; the wrapper proof_greedy_wide_cbmc_contract proves the translated CBMC contract'),
    'proof_lz4_frame': ('lz4_frame.py', 'shipping framing loop; CBMC allocation establishes scratch geometry/alignment'),
    'lzvn_decode': ('lzvn_decode_native.py', 'shipping computed-goto body and all 256 table entries; the wrapper lzvn_decode_cbmc_contract proves the translated LZVN_DECODE_CONTRACT from the body contract; copy, extract and small-distance contracts are CBMC targets'),
    'lzvn_encode_fast_impl': ('lzvn_fast_loop.py', 'shipping fast loop and 14 mode specializations (133/133 goals, progress mutant rejected); calls emit/emit_literal under their translated CBMC contracts; fast_find, index_match, skip_step and store8 keep hand-written contracts; the wrapper proof_fast_impl_cbmc_contract proves the translated CBMC contract'),
    'proof_zbm_frame': ('zbm_frame.py', 'shipping framing loop induction (147/147 goals, 3/3 mutants rejected); proves spatial safety, loop variant termination, base address preservation, and output length bound'),
    'lzfse_decode_literals_baseline': ('lzfse_literals_native.py', 'baseline literal hot loop; verified via frama/lzfse_literals_native.py and frama/lzfse_frame_step_bridge.py'),
    'lzfse_decode_literals_bmi2': ('lzfse_literals_native.py', 'BMI2 literal hot loop clone, token-identical to baseline (simd/check_bmi2_clone.py); verified via frama/lzfse_literals_native.py and frama/lzfse_frame_step_bridge.py'),
    'lzfse_decode_lmd_baseline': ('lzfse_lmd_native.py', 'baseline LMD hot loop; verified via frama/lzfse_lmd_native.py and frama/lzfse_frame_step_bridge.py'),
    'lzfse_decode_lmd_bmi2': ('lzfse_lmd_native.py', 'BMI2 LMD hot loop clone, token-identical to baseline (simd/check_bmi2_clone.py); verified via frama/lzfse_lmd_native.py and frama/lzfse_frame_step_bridge.py'),
    'crushlzfse_encode_base_fast_impl': ('lzfse_fast_loop.py', 'shipping LZFSE fast loop across all 14 modes on the real encoder state (every field and block array): 137 obligations; keeps the block invariant, the output range and the buffer fields; depends on crushlzfse_fast_find, crushlzfse_fast_index_match and crushlzfse_fast_skip (CBMC contracts, matched by review) and crushlzfse_fast_emit (same ACSL text, frama/lzfse_fast_emit.py); mutants are trial only (no refutation)'),
    'crushlzfse_encode_base_lazy_hw': ('lzfse_lazy_loop.py', 'shipping LZFSE lazy loop across all lookahead modes (0..2) and hash widths (1..32) on the real encoder state (323/323 obligations, 276 goals); depends on crushlzfse_lazy_search, crushlzfse_fast_emit, and backend literal contracts.'),
    'lzfse_push_lmd': ('lzfse_push_lmd.py', 'shipping LZFSE push_lmd bounds, match and literal counting, and wide copy loop (107/107 obligations, 3/3 mutants rejected; L or M nonzero is required, and lzfse_push_match checks it); proves memory safety, termination, and state preservation'),
    'lzvn_pareto_total_cost': ('lzvn_pareto_total_cost.py', 'shipping LZVN Pareto total cost minimum search (73 goals, 4/4 mutants rejected); proves memory safety, termination, the minimum property and a result in [-1, 1,000,000] with no assumption on the DP table; the wrapper proof_pareto_total_cost_cbmc_contract proves the translated CBMC contract'),
    'lzvn_zopt_commit': ('lzvn_zopt_commit.py', 'shipping LZVN optimal tuple commit loop (197 goals, 7/7 mutants rejected); the CBMC contract translated clause by clause is the proved contract; the loop checks every tuple (run within end_pos, distance in [1, 65535], match emit() can encode) so nothing is assumed of the DP output; proves memory safety, termination and the output bound under the translated emit/emit_literal contracts'),
    'lzfse_zopt_find_splits': ('lzfse_zopt_find_splits.py', 'shipping LZFSE optimal split point search and insertion sort (155/155 goals, 3/3 mutants rejected); proves spatial memory safety, loop variant termination, and bounded splits'),
    'lzvn_zopt_build_candidates': ('lzvn_zopt_build_candidates.py', 'shipping LZVN candidate search and stride loop (3/3 mutants rejected); proves spatial memory safety, loop variant termination, struct field preservation and candidate count bounds; the wrapper proof_build_candidates_cbmc_contract proves the translated CBMC contract (footprint only: the count bound is not in it); bt_insert_find keeps a hand-written contract with no proof'),
    'lzfse_zopt_build_candidates': ('lzfse_zopt_build_candidates.py', 'shipping LZFSE candidate search and stride loop (637/637 goals, 3/3 mutants rejected); proves spatial memory safety, loop variant termination, state preservation, and candidate count bounds'),
    'lzfse_zopt_commit': ('lzfse_zopt_commit.py', 'shipping LZFSE optimal tuple commit loop (294/294 goals, 3/3 mutants rejected); proves spatial memory safety, loop variant termination, and output bounds under backend match/literal contracts'),
    'lzvn_pareto_insert': ('lzvn_pareto_insert.py', 'shipping LZVN Pareto row insertion (731/731 obligations, row-shift mutant rejected); proves memory safety, the result slot, the in-row and cross-row frame, and the ghost-slot frame; the wrapper proof_pareto_insert_cbmc_contract proves the translated CBMC contract'),
    'lzvn_pareto_relax_match': ('lzvn_pareto_relax.py', 'shipping LZVN Pareto match relaxation (423/423 obligations, window-past-end mutant rejected); proves memory safety, the front invariant at a ghost slot, landing-row counts within capacity, and counts only growing, with insert under its proved contract'),
    'lzvn_literal_prefix_cost': ('lzvn_dp_helpers.py', 'shipping literal cost and tail (closed form lit_cost/lit_tail, tail-four mutant rejected); the literal step lemma bounds one-byte growth'),
    'lzvn_rep_extend': ('lzvn_dp_helpers.py', 'shipping repeat-distance cache and extension (cache stays sound, result within max_len, unchecked-hit mutant rejected); match_extend under its CBMC contract'),
    'lzvn_pareto_run_dp': ('lzvn_pareto_run_dp.py', 'shipping LZVN Pareto DP dispatch across k2, k4, k6, and generic (242 goals, 3/3 mutants rejected); proves spatial memory safety, separation, the return code and the tuple count bound OF THE DISPATCHER against hand-written contracts of the four bodies, which have no proof (the forward pass is open, COVERAGE.md); not bridged'),
    'run_dp_range': ('lzfse_run_dp_range.py', 'NOT the shipping body: a hand-written model of the iteration loop with stubbed callees; the script fails the extraction gate and has no goal lock, so its earlier 229/229 claim is not reproducible and it is registered as in-progress. The shipping DP is split into zopt_seed_costs_greedy (frama/lzfse_zopt_seed_greedy.py, proved on the shipping text), zopt_dp_forward and zopt_backtrack (frama/lzfse_zopt_dp_forward.py, frama/lzfse_zopt_backtrack.py, partial) and a shell; the shell proof (frama/lzfse_run_dp_range_shell.py) does not parse yet'),
    'zbm_build_compressed_chunk_row': ('row_chunk.py', 'shipping row builder body (the Frama-C script owns the goal count); the CBMC contract is the ACSL contract plus the trusted layout extras of frama/zbm_builder_bridge.py'),
    'zbm_build_compressed_chunk_fast': ('fast_builder.py', 'shipping fast builder body (the Frama-C script owns the goal count); the CBMC contract is the ACSL contract plus the trusted layout extras of frama/zbm_builder_bridge.py'),
    'zbm_build_compressed_chunk_dp': ('dp.py', 'shipping DP builder body (the Frama-C script owns the goal count); the CBMC contract is the ACSL contract plus the trusted layout extras of frama/zbm_builder_bridge.py'),
    'zbm_build_compressed_chunk_beam': ('beam.py', 'shipping beam builder body (the Frama-C script owns the goal count); the CBMC contract is the ACSL contract plus the trusted layout extras of frama/zbm_builder_bridge.py'),
}


# EXTERNAL_PROOFS entries whose CBMC-side contract is tied to the ACSL
# contract by a machine-checked bridge (script that proves one implies the
# other). Any other entry is matched by review only and fails --strict.
BRIDGED = {
    **{f'zbm_build_compressed_chunk_{n}': f'frama/zbm_builder_bridge.py: proof_{n}_cbmc_contract wrapper (the proving script\'s own generated program with the body cut)'
       for n in ('row', 'fast', 'dp', 'beam')},
    'lzvn_decode': 'frama/lzvn_decode_native.py: lzvn_decode_cbmc_contract wrapper',
    'emit_literal': 'frama/lzvn_literal.py: proof_emit_literal_cbmc_contract wrapper',
    'emit': 'frama/lzvn_match.py: proof_emit_cbmc_contract wrapper',
    'lzvn_encode_greedy_wide': 'frama/lzvn_greedy_loop.py: proof_greedy_wide_cbmc_contract wrapper',
    'lzvn_encode_fast_impl': 'frama/lzvn_fast_loop.py: proof_fast_impl_cbmc_contract wrapper',
    'lzvn_pareto_insert': 'frama/lzvn_pareto_insert.py: proof_pareto_insert_cbmc_contract wrapper',
    'lzvn_pareto_total_cost': 'frama/lzvn_pareto_total_cost.py: proof_pareto_total_cost_cbmc_contract wrapper',
    'lzvn_zopt_commit': 'frama/lzvn_zopt_commit.py: the translated CBMC contract is the proved contract',
    'lzvn_zopt_build_candidates': 'frama/lzvn_zopt_build_candidates.py: proof_build_candidates_cbmc_contract wrapper',
    'lzfse_decode_literals_baseline': 'frama/lzfse_contract_bridge.py, frama/lzfse_frame_step_bridge.py',
    'lzfse_decode_literals_bmi2': 'frama/lzfse_frame_step_bridge.py on the token-identical baseline (simd/check_bmi2_clone.py)',
    'lzfse_decode_lmd_baseline': 'frama/lzfse_contract_bridge.py, frama/lzfse_frame_step_bridge.py',
    'lzfse_decode_lmd_bmi2': 'frama/lzfse_frame_step_bridge.py on the token-identical baseline (simd/check_bmi2_clone.py)',
}


# Bodiless functions a WP run calls, keyed (script, name): (function whose
# CBMC or Frama-C proof enforces the clauses, bridge script or None, reason).
# A bridge script proves the WP model implies the enforced contract; None
# means the model is the enforced contract itself. 'review' marks a match by
# reading only, which fails --strict.
_CB = 'lzfse_contract_bridge.py'
_EM = 'lzfse_encode_matches.py'
_TS = 'lzfse_table_search.py'
# Contracts a WP script proves on the shipping body and other WP scripts
# assume through WP_MODELS with no bridge. wp_contract_mismatches() requires
# the caller's ACSL text to equal the prover's.
WP_PROVED = {
    'fse_normalize_freq': 'fse_normalize_freq.py',
    'lzfse_fast_encoder_table': 'lzfse_fast_encoder_table.py',
    'lzfse_fast_encode': 'lzfse_fast_encoder_table.py',
    'lzfse_table_search': 'lzfse_table_search.py',
    'crushlzfse_fast_emit': 'lzfse_fast_emit.py',
    'zbm_build_compressed_chunk_row': 'row_chunk.py',
    'zbm_build_compressed_chunk_fast': 'fast_builder.py',
    'zbm_build_compressed_chunk_dp': 'dp.py',
    'zbm_build_compressed_chunk_beam': 'beam.py',
}
_LIT = ('lzfse_literals_native.py', 'lzfse_literals_native32.py')
WP_MODELS = {
    **{(_CB, 'cbmc_' + n): (f, None, 'translated from the CBMC contract by the bridge script')
       for n, f in [('copy_literal_bytes', 'lzfse_copy_literal_bytes'),
                    ('copy_literal_wide', 'copy_literal_wide'), ('copy_match', 'lzfse_copy_match'),
                    ('copy_match_bytes', 'lzfse_copy_match_bytes'), ('decode_u32', 'fse_decode_u32'),
                    ('decode_u32_32', 'fse_decode_u32'), ('value_decode', 'fse_value_decode_u32'),
                    ('flush_next_literals', 'fse_in_flush_next'), ('flush_next_lmd', 'fse_in_flush_next'),
                    ('flush64_unchecked', 'fse_in_flush64_unchecked'),
                    ('init64', 'fse_in_checked_init64'), ('init32', 'fse_in_checked_init32'),
                    ('flush32', 'fse_in_checked_flush32'), ('store4', 'store4')]},
    **{(s, 'frama_lzfse_decode_literals'): ('lzfse_decode_literals_baseline', None,
                                             'LIT.CONTRACT, proved on the shipping loop')
       for s in (_CB, 'lzfse_frame_step_bridge.py')},
    **{(s, 'frama_lzfse_decode_lmd'): ('lzfse_decode_lmd_baseline', None,
                                        'LMD.CONTRACT, proved on the shipping loop')
       for s in (_CB, 'lzfse_frame_step_bridge.py')},
    ('lzfse_literals_native.py', 'proof_fse_init'): ('fse_in_checked_init64', _CB, 'bridge_init64'),
    ('lzfse_literals_native.py', 'proof_fse_flush_next'): ('fse_in_flush_next', _CB, 'bridge_flush_next_literals'),
    ('lzfse_literals_native.py', 'proof_fse_flush_unchecked'): ('fse_in_flush64_unchecked', _CB, 'bridge_flush64_unchecked'),
    ('lzfse_literals_native.py', 'proof_fse_decode'): ('fse_decode_u32', _CB, 'bridge_decode_u32'),
    ('lzfse_literals_native.py', 'proof_store4'): ('store4', _CB, 'bridge_store4'),
    ('lzfse_literals_native32.py', 'proof_fse_init'): ('fse_in_checked_init32', _CB, 'bridge_init32'),
    ('lzfse_literals_native32.py', 'proof_fse_flush32'): ('fse_in_checked_flush32', _CB, 'bridge_flush32'),
    ('lzfse_literals_native32.py', 'proof_fse_decode'): ('fse_decode_u32', _CB, 'bridge_decode_u32_32'),
    ('lzfse_lmd_native.py', 'proof_fse_flush_next'): ('fse_in_flush_next', _CB, 'bridge_flush_next_lmd'),
    ('lzfse_lmd_native.py', 'proof_value_decode'): ('fse_value_decode_u32', _CB, 'bridge_value_decode'),
    ('lzfse_lmd_native.py', 'proof_copy_literal_wide'): ('copy_literal_wide', _CB, 'bridge_copy_literal_wide'),
    ('lzfse_lmd_native.py', 'proof_copy_literal_bytes'): ('lzfse_copy_literal_bytes', _CB, 'bridge_copy_literal_bytes'),
    ('lzfse_lmd_native.py', 'proof_copy_match'): ('lzfse_copy_match', _CB, 'bridge_copy_match'),
    ('lzfse_lmd_native.py', 'proof_copy_match_bytes'): ('lzfse_copy_match_bytes', _CB, 'bridge_copy_match_bytes'),
    **{(s, 'proof_load8'): ('proof_load8', None, 'lzfse_load8 enforces r_ok(p, 8) and an empty frame on the shipping load8')
       for s in _LIT + ('lzfse_lmd_native.py',)},
    # lzfse_declared_len.py is not composed with anything: CBMC lzfse_declared_len
    # proves the shipping body with loop invariants. Its models match by reading.
    ('lzfse_declared_len.py', 'load4'): ('proof_load4', 'review', 'lzvn_load4: r_ok(p, 4), empty frame'),
    ('lzfse_declared_len.py', 'lzfse_decode_v2_header_size'): ('proof_header_size', 'review', 'lzfse_header_size: r_ok(p, 32), empty frame'),
    ('lzfse_declared_len.py', 'lzfse_check_block_header_v1'): ('lzfse_check_block_header_v1', 'review', 'r_ok(header), empty frame'),
    ('lzfse_declared_len.py', 'proof_decode_v1'): ('lzfse_decode_v1', 'review', 'ghost header_size stands for (uint32_t)packed_fields[2], which the CBMC ensures bounds'),
    ('lzfse_declared_len.py', 'proof_header_memcpy'): ('proof_memcpy', 'review', 'TRUSTED memcpy at n == sizeof(*out)'),
    # The FSE back end. Its value-carrying copy and zeroing models are not
    # here: they are listed as assumptions in COVERAGE.md (LZFSE encoder).
    **{(s, f): (p, None, f'{t} enforces the same requires, ensures and an empty frame on the shipping map')
       for s in (_EM, _TS)
       for f, p, t in (('l_base_from_value', 'proof_l_symbol', 'lzfse_l_symbol'),
                       ('m_base_from_value', 'proof_m_symbol', 'lzfse_m_symbol'),
                       ('lzfse_d_symbol', 'proof_d_symbol', 'lzfse_d_symbol'))},
    (_EM, 'load4'): ('proof_load4', None, 'lzvn_load4 enforces r_ok(p, 4) and an empty frame on the shipping load4'),
    (_EM, 'store8'): ('proof_store8', None, 'lzfse_store8 enforces w_ok(p, 8) and that 8-byte frame on the shipping store8'),
    (_EM, 'proof_memcpy8'): ('proof_memcpy', None, 'TRUSTED memcpy at n == 8; the model states its requires and frame, no values'),
    (_EM, 'proof_encode_v1_freq_table'): ('proof_encode_v1_freq_table', None,
                                          'lzfse_encode_v1_freq_table enforces the same requires, frame and ensures on the shipping writer'),
    (_EM, 'proof_encode_v1_state'): ('proof_encode_v1_state', None,
                                     'lzfse_encode_v1_state enforces the same requires and 32-byte frame on the shipping writer'),
    **{('zbm_builder_bridge.py', f): (f, None, f'the proving script\'s own contract text with the body cut; the body is proved by frama/{WP_PROVED[f]}')
       for f in ('zbm_build_compressed_chunk_row', 'zbm_build_compressed_chunk_fast',
                 'zbm_build_compressed_chunk_dp', 'zbm_build_compressed_chunk_beam')},
    **{(s, f): (f, None, f'same ACSL text, proved on the shipping body by frama/{WP_PROVED[f]}')
       for s, f in ((_EM, 'fse_normalize_freq'), (_EM, 'lzfse_fast_encoder_table'),
                    (_EM, 'lzfse_fast_encode'), (_EM, 'lzfse_table_search'),
                    (_TS, 'lzfse_fast_encoder_table'),
                    ('lzfse_fast_loop.py', 'crushlzfse_fast_emit'),
                    ('lzfse_lazy_loop.py', 'crushlzfse_fast_emit'))},
}


def body_match_results(root):
    """Targets whose enforced body differs from a primary shipping
    configuration, from gates/body_match.py's JSON if present."""
    path = root / 'harness/build/gates/body_match.json'
    if not path.exists():
        return None
    differs = {}
    for r in json.loads(path.read_text()):
        if r.get('status') in ('differs', 'no-config', 'no-definition', 'assume-in-codec') and \
                r.get('primary', True) and not r.get('allowed'):
            differs.setdefault(r['target'], []).append(r.get('config', r['status']))
    return differs


def wp_undefined(root):
    """Bodiless, called functions in each WP run, from wp_common evidence."""
    found = {}
    for path in (root / 'harness/build').glob('**/*.evidence.json'):
        try:
            data = json.loads(path.read_text())
        except ValueError:
            continue
        if not isinstance(data, dict):
            continue
        for u in data.get('undefined_functions') or []:
            name = u['name'] if isinstance(u, dict) else u
            found.setdefault(name, set()).add(f"{data.get('script')}:{data.get('name')}")
    return found


def acsl_contract(text, fn):
    """Whitespace-normalized ACSL block right before FN's declaration or
    definition in TEXT, with the definitions it uses, or None."""
    found = None
    for m in re.finditer(r'/\*@((?:(?!\*/).)*)\*/([^;{}/]*?)\b' + re.escape(fn) + r'\s*\(',
                         text, re.S):
        if re.fullmatch(r'\s*(?:[A-Za-z_]\w*[\s*]+)+', m.group(2)):
            found = ' '.join(m.group(1).split())
    if found is None:
        return None
    # The definitions of predicates and logic functions the contract names
    # are part of it.
    defs = {}
    for d in re.finditer(r'\b(?:predicate|logic\s+\w+)\s+(\w+)\s*[({=][^;]*;', text):
        defs.setdefault(d.group(1), set()).add(' '.join(d.group(0).split()))
    used = sorted(n for n in defs if re.search(r'\b' + n + r'\b', found))
    return (found,) + tuple(' | '.join(sorted(defs[n])) for n in used)


def wp_contract_mismatches(root):
    """WP_MODELS entries naming a WP_PROVED function with no bridge, whose
    caller's ACSL contract differs from the prover's, or whose generated
    programs are missing."""
    runs = {}
    for path in (root / 'harness/build').glob('**/*.evidence.json'):
        try:
            data = json.loads(path.read_text())
        except ValueError:
            continue
        if isinstance(data, dict) and data.get('expected_success'):
            c = path.with_name(path.name.replace('.evidence.json', '.c'))
            if c.exists():
                runs.setdefault(data.get('script'), []).append(c)
    out = []
    for (caller, f), (enf, bridge, _) in sorted(WP_MODELS.items()):
        if enf not in WP_PROVED or bridge is not None:
            continue
        prover = WP_PROVED[enf]
        theirs = {acsl_contract(p.read_text(), enf) for p in runs.get(prover, [])} - {None}
        mine = {acsl_contract(p.read_text(), f) for p in runs.get(caller, [])} - {None}
        if not theirs or not mine:
            out.append(f'{caller}:{f}: no generated program for {caller if not mine else prover}')
        elif len(theirs) != 1 or mine != theirs:
            out.append(f'{caller}:{f}: ACSL contract differs from frama/{prover}')
    return out


def pinned_results(proofs):
    """The newest results file that records a proof tree hash."""
    for path in sorted(proofs.glob('results-*.json'), reverse=True):
        data = json.loads(path.read_text())
        if 'tree_sha256' in data:
            return path, data
    return None, None


def inventory(root, with_results=True):
    proofs = root / 'harness/proofs'
    runner = (proofs / 'run.sh').read_text().replace('\\\n', ' ')
    targets = []
    for line in runner.splitlines():
        if not line.startswith('register '):
            continue
        fields = shlex.split(line)
        _, name, source, include, defines, enforce, replace, *options = fields
        text = (proofs / source).read_text()
        targets.append(dict(name=name, source=source, include=include,
                            defines=defines, enforce=enforce,
                            replace=replace.split(), options=options,
                            assumptions=re.findall(
                                r'__CPROVER_assume\((.*?)\);', text, re.S)))
    if not with_results:
        return dict(targets=targets)

    sys.path.insert(0, str(proofs / 'frama'))
    from wp_common import tree_hash
    from registry import classify
    path, results = pinned_results(proofs)
    current = tree_hash(root)
    valid = results is not None and results['tree_sha256'] == current
    status = {p['name']: p['status'] for p in results['proofs']} if valid else {}
    frama_status = {f['script']: f['status'] for f in results['frama']} if valid else {}
    for target in targets:
        target['pinned_status'] = status.get(target['name'], 'not replayed')
        if target['name'] in LEGACY_TARGETS:
            target['legacy_configuration'] = LEGACY_TARGETS[target['name']]
        if target['name'] in OPEN_TARGETS:
            target['open'] = OPEN_TARGETS[target['name']]
        if target['name'] in INTERFACE_DEPENDENT:
            target['interface_dependent'] = INTERFACE_DEPENDENT[target['name']]

    shipping_diff = body_match_results(root)
    enforcing, legacy, not_passing, wrong_body = {}, {}, {}, {}
    for target in targets:
        function = target['enforce']
        if not function:
            continue
        if shipping_diff is not None and target['name'] in shipping_diff:
            # A pass on a body that is not the shipping one enforces nothing.
            wrong_body.setdefault(function, []).append(
                dict(target=target['name'], configs=shipping_diff[target['name']]))
            continue
        if target['name'] in OPEN_TARGETS or target['pinned_status'] != 'pass':
            not_passing.setdefault(function, []).append(
                dict(target=target['name'], status=target['pinned_status']))
        elif target['name'] in LEGACY_TARGETS:
            legacy.setdefault(function, []).append(target['name'])
        else:
            enforcing.setdefault(function, []).append(target['name'])
    external = {}
    for function, (script, note) in EXTERNAL_PROOFS.items():
        external[function] = dict(script='frama/' + script, note=note,
                                  pinned_status=frama_status.get(script, 'not replayed'))
    unresolved = {}
    for target in targets:
        for function in target['replace']:
            if (function in enforcing or function in TRUSTED or
                    external.get(function, {}).get('pinned_status') == 'pass'):
                continue
            unresolved.setdefault(function, []).append(target['name'])
    enforced_names = set(enforcing) | set(TRUSTED) | {
        f for f, e in external.items() if e.get('pinned_status') == 'pass'} | {
        f for f, s in WP_PROVED.items() if frama_status.get(s) == 'pass'}
    def modeled(f, where):
        entry = WP_MODELS.get((where.split(':')[0].split()[0], f))
        return entry is not None and entry[0] in enforced_names and (
            entry[1] in (None, 'review') or frama_status.get(entry[1]) == 'pass')
    stubs = {}
    for f, where in wp_undefined(root).items():
        left = sorted(w for w in where if not modeled(f, w))
        if f not in enforced_names and left:
            stubs[f] = left
    review_models = sorted(f'{s}:{f}' for (s, f), e in WP_MODELS.items() if e[1] == 'review')
    unbridged = sorted(f for f in EXTERNAL_PROOFS if f not in BRIDGED)
    # Independent of results: a replaced contract with no registered
    # enforcing target, Frama-C proof or trusted model at all.
    registered = {t['enforce'] for t in targets if t['enforce']}
    unregistered = sorted({f for t in targets for f in t['replace']
                           if f not in registered and f not in TRUSTED and f not in EXTERNAL_PROOFS})
    static = dict(
        replacement_contracts_with_no_enforcing_proof=unregistered,
        enforcing_targets_on_non_shipping_body=wrong_body,
        body_match_not_run=shipping_diff is None,
        external_proofs_without_bridge=unbridged,
        wp_stubs_without_enforcement=stubs,
        wp_proved_contract_mismatches=wp_contract_mismatches(root))
    return dict(
        static_failures=static,
        strict_failures=dict(static,
            results_not_matching_tree=not valid,
            replacement_contracts_without_explicit_enforcement=sorted(unresolved),
            wp_models_matched_by_review=review_models),
        pinned_results=dict(file=path.name if path else None,
                            commit=results.get('commit') if results else None,
                            tree_sha256=results.get('tree_sha256') if results else None,
                            current_tree_sha256=current, matches_current_tree=valid),
        targets=targets,
        explicit_contract_enforcement=enforcing,
        legacy_configuration_enforcement=legacy,
        contract_targets_not_passing=not_passing,
        unenforced_dispatch_contracts=UNENFORCED_DISPATCH,
        open_targets=OPEN_TARGETS,
        interface_dependent_targets=INTERFACE_DEPENDENT,
        superseded_targets=SUPERSEDED,
        trusted_models=TRUSTED,
        external_proof_boundaries=external,
        replacement_contracts_without_explicit_enforcement=unresolved,
        frama_targets={name: frama_status.get(name, 'not replayed')
                       for name, group in sorted(classify(proofs / 'frama').items())
                       if group in ('proof', 'in_progress')})


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[2]
    result = inventory(root)
    print(json.dumps(result, indent=2))
    # --strict: everything, including a passing results file for this tree.
    # --strict-static: only checks that do not depend on results (replay.py
    # collect runs it before the results file exists).
    mode = 'strict_failures' if '--strict' in sys.argv else (
        'static_failures' if '--strict-static' in sys.argv else None)
    if mode:
        bad = {k: v for k, v in result[mode].items() if v}
        for k, v in bad.items():
            n = len(v) if isinstance(v, (list, dict)) else ''
            print(f'STRICT FAIL {k} {n}', file=sys.stderr)
        sys.exit(1 if bad else 0)
