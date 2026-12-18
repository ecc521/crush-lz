"""Which Python files in this directory are WP proof scripts.

Every .py here must be in exactly one group; replay.py and inventory.py
refuse an unlisted file, so a new script is never silently skipped.

  PROOFS       run by replay.py; must pass.
  IN_PROGRESS  run by replay.py and reported as "in-progress", never as a
               pass; check_results.py lists them without failing on them.
  LIBRARY      imported by scripts, never run.
  GATES        solver-free checks run by `make proof-gates` and by
               replay.py collect.
"""
from pathlib import Path

PROOFS = (
    'append_bitmap.py', 'bitmap_metadata.py',
    'build_metadata.py', 'byte_frame.py', 'commit_block.py',
    'count_init.py', 'fast_builder.py', 'fast_compose.py',
    'fast_meta2.py', 'fast_tail.py', 'fold_values.py',
    'fse_normalize_freq.py', 'fused_metadata.py', 'literal_recompute.py',
    'literal_row.py', 'literal_totals.py', 'literal_writer.py',
    'lzfse_contract_bridge.py', 'lzfse_declared_len.py',
    'lzfse_encode_matches.py', 'lzfse_fast_emit.py',
    'lzfse_fast_encoder_table.py', 'lzfse_fast_loop.py',
    'lzfse_frame_step_bridge.py', 'lzfse_lazy_loop.py',
    'lzfse_literals_native.py', 'lzfse_literals_native32.py',
    'lzfse_lmd_native.py', 'lzfse_push_lmd.py',
    'lzfse_table_search.py', 'lzfse_zopt_build_candidates.py',
    'lzfse_zopt_commit.py', 'lzfse_zopt_find_splits.py',
    'lzfse_zopt_seed_greedy.py',
    'lzvn_decode_native.py', 'lzvn_dp_helpers.py', 'lzvn_fast_back.py',
    'lzvn_fast_best.py', 'lzvn_fast_loop.py', 'lzvn_greedy_loop.py',
    'lz4_frame.py', 'lzvn_literal.py', 'lzvn_match.py', 'lzvn_pareto_backtrack.py',
    'lzvn_pareto_insert.py',
    'lzvn_pareto_relax.py', 'lzvn_pareto_run_dp.py',
    'lzvn_pareto_total_cost.py', 'lzvn_zopt_build_candidates.py',
    'lzvn_zopt_commit.py', 'metadata_bounds.py', 'metadata_selectors.py',
    'output_frame.py', 'period_metadata.py',     'score_trial.py', 'selector_budget.py',
    'selector_preflight.py', 'selector_steps.py', 'selector_tight.py',
    'snapshot.py', 'snapshot_values.py',
    'table_category.py', 'tail_counts.py', 'top_counts.py', 'top_values.py',
    'trailing_table.py', 'zbm_frame.py', 'zbm_neon_footprints.py',
    'zbm_sse_footprints.py',
    'zbm_builder_bridge.py', 'zbm_cbmc_models.py',
)
IN_PROGRESS = {
    'dp.py': 'LZBITMAP DP tier and builder: proof_dp_row proved and locked (5876 goals); dp_decide has no lock entry yet (COVERAGE.md, LZBITMAP Frama-C scripts)',
    'fast_loop.py': 'LZBITMAP fast search loop: popcount_table proves but has no lock entry; portable variant 12381 goals, a full run has not completed; neon/sse never ran (COVERAGE.md)',
    'row_chunk.py': 'LZBITMAP row builder: row_chunk proved and locked (3914 goals); mutant row_chunk_no_short_first only times out, even at 600 s (COVERAGE.md)',
    'row_generic.py': 'LZBITMAP generic row loop: dead-code smoke failures, run did not finish (COVERAGE.md)',
    'row_loop.py': 'LZBITMAP AVX2 row loop: static gates pass, no complete WP run (COVERAGE.md)',
    'selector_wide.py': 'LZBITMAP wide selector: proved and locked (196 goals); mutant vector_overrun only times out, even at 600 s (COVERAGE.md)',
    'beam.py': 'LZBITMAP beam: sort, select, trials and decide proved and locked; beam_builder 2052/2053 (emit_literals requires_20 part 6, the literal prefix sum after snapshot restore) (COVERAGE.md)',
    'lzvn_pareto_body.py': 'generic DP forward pass; not proved: 2096 Valid / 198 Failed (timeouts) in a partial 20 s run, frame facts after calls (COVERAGE.md, LZVN optimal)',
    'lzfse_run_dp_range.py': 'hand-written model of the run_dp_range loop; fails the extraction gate and has no goal lock, so it never proved the shipping DP (COVERAGE.md, LZFSE optimal DP)',
    'lzfse_zopt_backtrack.py': 'shipping zopt_backtrack; row, best, prev and emit proved and locked; shell proved and locked (mutant ignore_walk_overflow only times out), walk 567/569 (COVERAGE.md, LZFSE optimal DP)',
    'lzfse_zopt_dp_forward.py': 'shipping zopt_dp_forward; partial (COVERAGE.md, LZFSE optimal DP)',
    'lzfse_run_dp_range_shell.py': 'shipping run_dp_range driver over callee stubs; not yet parsing (COVERAGE.md, LZFSE optimal DP)',
}
LIBRARY = {
    'wp_common.py': 'verify() and the WP gates',
    'cbmc_acsl.py': 'CBMC contract to ACSL translation for bridge wrappers',
    'row_common.py': 'shared LZBITMAP row-search slices',
    'lzfse_zopt_dp_common.py': 'shared ACSL for the LZFSE optimal-parse DP proofs',
    'rewrite_check.py': 'exact-rewrite check behind transformed= (README, Extraction)',
    'lzvn_pareto_acsl_common.py': 'shared Pareto front ACSL',
    'registry.py': 'this file',
}
GATES = {
    'ghost_generalization.py': 'ghost family gate (README, Proof gates)',
}


def classify(directory=Path(__file__).parent):
    """{file: group} for every .py in DIRECTORY; raises on an unlisted,
    missing or doubly listed file."""
    groups = dict(proof=set(PROOFS), in_progress=set(IN_PROGRESS),
                  library=set(LIBRARY), gate=set(GATES))
    out, errors = {}, []
    for group, names in groups.items():
        for name in names:
            if name in out:
                errors.append(f'{name} is listed as both {out[name]} and {group}')
            out[name] = group
    present = {p.name for p in Path(directory).glob('*.py')}
    errors += [f'{n} is not in frama/registry.py: add it to PROOFS, IN_PROGRESS, LIBRARY or GATES'
               for n in sorted(present - set(out))]
    errors += [f'{n} is in frama/registry.py but does not exist' for n in sorted(set(out) - present)]
    if errors:
        raise SystemExit('frama script registry:\n  ' + '\n  '.join(errors))
    return out
