# Memory-safety coverage

This is the inventory of what the proofs establish, codec by codec, and what
each result trusts. [README.md](README.md) explains how the proofs work.

## Scope

In scope: our C decoders and encoders for LZ4, LZVN, LZFSE and LZBITMAP,
their framing, scratch ownership and public C APIs, including the chained and
chunk APIs. The property is memory safety: no out-of-bounds access, no
undefined behavior, loops that terminate, and the documented status codes.
Output bytes are proved only for the finite helpers named below.

Out of scope:

- **LZMESH**, which is safe Rust (`#![forbid(unsafe_code)]`). No proof
  target covers it.
- The vendored upstream LZ4 compressor. Its capacity, scratch and
  return-value contracts are trusted (`TRUSTED` in `inventory.py`).
- Rust safe wrappers, FFI, worker ownership and native dispatch. These are
  reviewed and tested, not proved. The C-source proofs say nothing about
  compiled binaries or Rust behavior.
- Whole-stream byte correctness of any decoder or encoder. That is covered
  by fuzzing and the conformance suite.

## What counts as evidence

A registered target, a passing run and a proof of the shipping
implementation are different claims. A result counts only when verification
completes, every reachability witness is found, and the applicable mutants
are rejected. A timeout, an incomplete log or an unwitnessed goal does not
count. Reduced sizes, changed constants, omitted operations or stubbed
project functions cannot stand in for the shipping code.

Some registered CBMC targets check a reduced configuration and are not
counted as shipping evidence (`LEGACY_TARGETS` in `inventory.py`). In each
case a Frama-C proof covers the shipping body:

| CBMC target | Configuration it checks | Shipping proof |
|---|---|---|
| `lzvn_decode` | Portable switch, shipped only without labels-as-values (MSVC) | `frama/lzvn_decode_native.py` |

Two registered CBMC targets do not complete within 48 GiB and are not
counted: `emit_literal_exact` and `lzvn_encode_greedy_wide_native`. The Frama-C proofs in the table rows below
cover those bodies.

## Registry

```sh
python3 harness/proofs/inventory.py > coverage.json
```

prints the CBMC registry from `run.sh` (263 targets), each harness's
assumptions, which target enforces each contract, every replaced contract
without an enforcing target, and the Frama-C scripts (63). It counts a
contract as enforced only when a results file written by
`replay.py collect` matches the current proof tree hash. No results file is
checked in, so run a replay first:

```sh
python3 harness/proofs/replay.py run --budget 56
python3 harness/proofs/replay.py collect --out harness/proofs/results-DATE.json
```

Every contract that a CBMC target replaces is enforced by another registered
target, modelled in `TRUSTED`, or proved by a Frama-C script listed in
`EXTERNAL_PROOFS`. The dispatcher-only contracts list
(`UNENFORCED_DISPATCH`) is empty.

Goal and property counts below are from the most recent full replay. They
move when the source changes. Each Frama-C runner checks a minimum goal count
and requires every goal to be proved, so a count is a sanity check, not part
of the claim.

## Decoders

| Area | Proved | Trusted or not covered |
|---|---|---|
| LZ4 | `crushlz4_decode_buffer` is memory safe and terminates for every source and destination size up to the 2^48 object bound, including NULL `dst` with any `dst_size`. It never reports `*out_len > dst_size` and returns only documented status codes. Three composed CBMC targets: `lz4_copy_match`, `lz4_decode_block`, `lz4_decode`. All 16 decoder mutants are caught. | Source and destination are separate objects. `decode_block` requires non-aliasing and `crushlz4.h` documents it; in-place decoding is outside the API. |
| LZBITMAP | `zbm_decode`, `zbm_handle_chunk`, `zbm_handle_compressed_chunk` and `zbm_decode_pairs`, with their 19 dependencies down to the blend, selector-load and copy wrappers, on three configurations: portable, native NEON (`_neon`) and native SSE (`_sse`). Malformed streams included. Source and destination may be disjoint ranges of one allocation, in either order. `out_len` may be NULL, its own object, or a separate range of any allocation. `zbm_blend8_correct` and `zbm_table_correct` prove exact blend bytes and table extraction. NEON and SSE wrapper footprints are proved in Frama-C (`frama/zbm_neon_footprints.py`, `frama/zbm_sse_footprints.py`). | Native intrinsic semantics are C models validated against hardware ([simd/README.md](simd/README.md)). Compiler code generation for intrinsics. Whole-stream output bytes. |
| LZVN | `frama/lzvn_decode_native.py` proves the shipping computed-goto body (1,775 goals), including termination. The generator checks the 256-entry `opc_tbl`, the four dispatch sites and three backedges, and that no other label address or computed goto remains. The same run proves a wrapper whose contract is translated clause by clause from the CBMC `LZVN_DECODE_CONTRACT`, so callers' CBMC proofs consume a proved contract. `lzvn_decode_resume` proves unbounded re-entry. `lzvn_decode_buffer` and `crushlzvn_decode_buffer` enforce their contracts, including nullable empty buffers and exhausted output. Shared-allocation source and destination spans are covered. | The CBMC-to-ACSL primitive table and CBMC's object-size bound. The MSVC-only portable switch commits different state on two failure returns. A call truncated mid-op returns a position that is safe to re-enter but is not a semantic resume point, as the header documents. Compiled dispatch is outside both tools. |
| LZFSE frame | `lzfse_decode_frame` proves the unbounded shipping frame loop at full table sizes, with symbolic source and destination objects and a resumable entry state. Its rank is `2 * (src_end - src) + (block_magic != 0)`. `frama/lzfse_frame_step_bridge.py` proves that the frame's literal and LMD contracts follow from the shipping-step contracts for both 32- and 64-byte copy margins. Builder contracts include their real decoder-table write footprints. Table validity is `LZFSE_PROOF_TABLES_OK`: one row per table at nondeterministic ghost indices, read from the real storage, so a proof that holds for every index stands for every row (`lzfse_table_builder_bridge` checks that the predicate is exactly the queried rows). `lzfse_decode_frame_x86` repeats the frame on x86-64 without BMI2 (32-byte copy margin, no lookahead refill, CPUID memo in the write frame). `lzfse_wrap_*` and `lzfse_dispatch_*` enforce the hot-loop wrappers in both dispatch configurations. The CBMC frame mutants are caught. | The frame contract interface is `lzfse_frame_interface.h`; its premises are stated there. `fse_literal_frame_rows` enforces the literal builder's row clause (`ret == 0` keeps the queried row valid) on the shipping body (20 GiB memory cap). The value builder's row clause is not enforced on the unmodified body: with the frame row predicate as loop invariants over the shipping eight-byte `memcpy` stores, the direct proof of the L table used all of a 48 GiB memory cap plus 12 GiB of swap during propositional reduction, before reaching a formula, and was stopped there. Its row evidence is the `fse_{l,m,d}_table_coverage` and `_preserve` targets, which run the builder with `LZFSE_TABLE_VALUE_PROOF` instrumentation, so body_match reports that seam. The x86-64-v3 (BMI2 build) frame composition has no separate target; its hot loops are the token-identical baseline bodies. WP times out on the bridge mutants `lmd_missing_span` and `value_result_past_l_limit`. The second is killed in CBMC: `lzfse_tuples_l_value_past_limit` applies the same weakened `fse_value_decode_u32` ensures and `lzfse_lmd_resume_tuples` finds a DST_FULL state with `l_value` 316. `lmd_missing_span` deletes a requires of the frame's LMD contract; no CBMC-enforced body depends on it (the hot loop is enforced only by WP), so it stays unkilled and the WP bridge is the only check of that clause. The bridge reads CBMC `r_ok`/`w_ok` as `\object_pointer` plus the byte range in hypotheses and goals alike, so a callee's size-0 live-object requirement is proved at each call, and the WP models state it too. |
| LZFSE literals | `frama/lzfse_literals_native.py` proves the shipping 64-bit bulk and checked loops for every declared literal count (625 goals), with the ARM lookahead configuration as a second run. `frama/lzfse_literals_native32.py` proves the 32-bit checked path (192 goals). Both use exact FSE primitive contracts. | A valid literal decoder table and starting states are preconditions; the table rows below discharge them. |
| LZFSE L/M/D | `frama/lzfse_lmd_native.py` proves the shipping LMD loop (1,246 goals), including termination and resume, in the baseline and ARM lookahead configurations. A separate result check proves that `DST_FULL` fills the output and preserves the starting-state predicate for the next call. `lzfse_lmd_resume` proves the pending L/M branch with copy helpers replaced by their proved contracts. `lzfse_lmd_distance_check` proves the shipping one-compare distance check equal to the two-compare form WP verifies. | WP cannot reason through the sign-extended wrap in the shipping distance check, so the script substitutes the two-compare form; the CBMC target ties them together. The 32-bit LMD refill (`fse_in_flush2` on 32-bit targets) is not proved: every LMD proof is 64-bit, where it is the constant 0. WP rejects `wide_margin` and `no_d_check` and times out on `no_l_check` and `big_budget`; CBMC kills both on the shipping body: `lzfse_tuples_no_l_check` (2 tuples, `lit + L` leaves the literal buffer) and `lzfse_tuples_big_budget` (`lzfse_lmd_resume_tuples3`, three tuples so two skip the check, DST_FULL with the literal cursor past `n_literals`). |
| FSE tables and bitstream | 64- and 32-bit pull, initialization, checked refill, unchecked refill and ARM64 lookahead refill are exact CBMC targets; refills load only bytes inside the input. `lzfse_decoder_tables_zero` proves the initializer zeroes every table entry. `fse_literal_table_valid` and the `fse_{l,m,d}_table_coverage` and `_preserve` targets follow an arbitrary row through the shipping builders from zeroed storage or a previous valid table. `fse_value_symbol_bounds`, `fse_value_symbol_row` and `fse_value_unpack` prove symbol limits, row arithmetic and the eight-byte store layout. `lzfse_table_builder_bridge` and `lzfse_table_predicate_bridge` connect builder results to the frame's table-validity predicate. | CBMC kills a wrong-sum edit in both builders (`fse_literal_wrong_sum`, `fse_value_wrong_sum`): the sum loop's bound invariant `sum_of_freq <= i * 65535` fails after a step, which all-65535 frequencies reach. The literal preservation targets need a 16 GiB memory cap. |
| LZFSE buffer APIs | `crushlzfse_decode_buffer`, `lzfse_decode_buffer_with_scratch` and `lzfse_decode_buffer`, each also on x86-64 without BMI2 (`_x86`), for any object size up to the model bound, with allocation failure enabled, NULL and zero-length buffers, shared-allocation source and destination spans, and an `out_len` in the same allocation. | |
| LZFSE declared length | `frama/lzfse_declared_len.py` proves the native framing loop with no block-count cap (187 goals). `lzfse_declared_len` (including short input) and `lzfse_declared_len_alias` cover the CBMC side; header-size, unpack and short-input targets prove the header components. | Integer overflow of the declared total is outside the spatial guarantee. Rust sizing callers are reviewed, not proved. The WP script's callee models (`load4`, `lzfse_decode_v2_header_size`, `lzfse_check_block_header_v1`, `proof_decode_v1`, `proof_header_memcpy`) match the enforcing CBMC contracts by reading only (`inventory.py` `WP_MODELS`, `review`); nothing composes with the script, so the CBMC target is the evidence. |

### LZBITMAP decoder alias geometry

The documented contract (`docs/lzbitmap-format.md`) keeps source,
destination and the length result in separate storage ranges.

- `crushlzbitmap_decode_buffer`: `src` is NULL or `src_size` readable bytes.
  `dst` is NULL (size probe, any `dst_size`) or `dst_size` writable bytes.
  They are separate allocations or disjoint ranges of one allocation, in
  either order (`zbm_any_buffers`, with a witness that decodes with both in
  one object). The decoder takes no scratch.
- Inside, `ZBM_DISJOINT` states the separation: the frame loop invariant,
  `zbm_handle_chunk`, `zbm_handle_compressed_chunk`, `ZBM_STATE_OK`,
  `zbm_decode_pairs` and `zbm_patch_literals` require the chunk (or literal
  span) and the remaining output to be disjoint. `zbm_copy_fwd` accepts a
  source before or after the destination.
- History reads (`dest - period`, `dest - prewritten`) stay inside the output
  written so far. The blend base is 8 or more bytes before `dst` (pair and
  block loops, `period >= 8`) or `dst` itself (`zbm_patch_literals`). The
  wrapper contract allows any overlap of base and `dst`; the in-place case
  has a reachability witness and an exact-value proof on every branch.

## Encoders

| Area | Proved | Trusted or not covered |
|---|---|---|
| LZ4 wrapper | Header, alignment, query and API targets; `lz4_encode_allocation` proves allocation, scratch alignment and the encode contract. `frama/lz4_frame.py` proves the shipping framing loop (738 goals). Short-scratch, header-overrun, bound-floor, no-capacity and no-progress mutants are rejected. | The upstream LZ4 compressor. |
| LZVN emitters and greedy | `frama/lzvn_literal.py` and `frama/lzvn_match.py` prove the native literal and generic match emitters over all supported lengths, with CBMC footprint targets for their loads, stores and wide copies. `frama/lzvn_greedy_loop.py` proves the shipping greedy loop and its seven native width wrappers (1,356 goals) and, through `proof_greedy_wide_cbmc_contract`, the CBMC contract callers replace it with; the step it calls is declared with the CBMC step contract. `lzvn_encode_greedy_wide_buffer`, `lzvn_encode_literal_only_buffer` and the end-marker target pass CBMC. `crushlzvn_scratch` proves the greedy history arrays and the optimal parse's arrays are ordered, disjoint ranges of one scratch allocation. | |
| Match extension | `match_extend` (`lzfse_internal.h`) is proved on each shipping body: the portable scalar loop (`lzvn_match_extend`), DUAL64 on arm64 (`lzvn_match_extend_dual64`) and SSE2 on x86-64 (`lzvn_match_extend_sse2`, intrinsics through the validated SSE models). Each terminates and reads within `max_length + 7` bytes of both inputs. The contract requires `max_length <= UINT32_MAX - 16`: above it the SIMD loop test `length + 16 <= max_length` wraps and the loop does not end. The CBMC targets that replace it (`lzvn_find_matchN`, `crushlzfse_fast_find`, `crushlzfse_fast_best`) prove their calls meet it. | `frama/lzfse_lazy_loop.py` declares `match_extend` without the bound. Calls in `bt_match.h`, `lzfse_encode_base.c` and `lzvn_rep_extend` are bounded by a constant or the block size on reading, not by a replacing proof. |
| LZVN fast | `lzvn_encode_fast_buffer` (CBMC). `frama/lzvn_fast_loop.py` proves the shipping fast loop across all 14 modes (133 goals) and, through `proof_fast_impl_cbmc_contract`, the CBMC contract callers replace it with; emitters are declared with their CBMC contracts. `crushlzfse_fast_find`, `lzvn_fast_skip_step`, `frama/lzvn_fast_back.py` and `frama/lzvn_fast_best.py` prove its search helpers. | The fast loop's calls to `crushlzfse_fast_find`, `crushlzfse_fast_index_match`, `lzvn_fast_skip_step` and `store8` use hand-written ACSL contracts; the CBMC targets for those helpers assert geometry but declare no contract to translate. |
| LZVN optimal | `lzvn_encode_optimal_buffer_pareto` (CBMC) composes `frama/lzvn_zopt_build_candidates.py`, `frama/lzvn_pareto_run_dp.py`, `frama/lzvn_pareto_total_cost.py` and `frama/lzvn_zopt_commit.py`. Its contract states the array layout the shipping initializers carve (`LZVN_ZOPT_LAYOUT_OK`, `LZVN_PARETO_LAYOUT_OK`) and writes only those footprints, so output may sit beside the arrays in one allocation. The two headers are separate objects at offset 0: `encode_block_optimal_dp` keeps them on its stack, and `crushlzvn_encode_block_optimal_dp` proves it establishes the requires. `lzvn_pareto_insert` is proved in both tools. | The four callee CBMC contracts are not bridged to their Frama-C proofs. `lzvn_pareto_total_cost` ensures a cost in [0, 1,000,000] and `lzvn_zopt_commit` reads tuples its contract does not describe; both hold only given the DP's output invariants, which `lzvn_pareto_run_dp`'s contract does not state. The DP emits repeat matches of length 2 at the previous distance. `emit`'s contract admits them (`frama/lzvn_match.py` proves the M == 2 repeat case), but `frama/lzvn_zopt_commit.py`'s tuple requires and emit stub still demand `M >= 3`. The DP's k2/k4/k6/generic bodies are bodiless in `frama/lzvn_pareto_run_dp.py`. `frama/lzvn_pareto_acsl_common.py` states the front invariant they must keep and the `lzvn_pareto_insert` contract they rely on (proved by `frama/lzvn_pareto_insert.py`: result slot holds the inserted state, other slots of the row keep their values, and slots outside the row, counts and worst costs at other positions are unchanged, stated by flat slot index); `frama/lzvn_pareto_relax.py` proves `lzvn_pareto_relax_match` keeps the front invariant at a ghost slot (`lzvn_proof_front_pos`, `lzvn_proof_front_slot`, logic constants, so the result holds for every slot), keeps landing-row counts within capacity and only grows counts (423/423; the window-past-end mutant is rejected; no-patch, wrong-src_slot and patch-next-slot mutants each fail only their target assertion, but stay unrejected: a WP run on that assertion alone gives CVC4 Timeout at 15 minutes and Z3 Failed (unknown error), never Invalid, so the mutant gate does not count them). It calls insert under a subset of its proved WP contract (same requires and assigns, verbatim ensures, checked by the script) and row arithmetic through two ghost lemma functions (`lzvn_proof_row_apart`, `lzvn_proof_rows_within`), whose ensures WP proves and which add a fact at one call site; quantified lemmas made every goal in the function time out. The front invariant is written out in the contract: WP folds the `front_at` predicate form poorly. Relax has no CBMC contract, so `inventory.py --strict` lists its WP proof under external proofs without a bridge; that is expected until a CBMC caller needs one. The K and generic DP bodies do not yet carry the front invariant. `frama/lzvn_dp_helpers.py` proves `lzvn_literal_prefix_cost` and `lzvn_rep_extend` (498/498, both mutants rejected) and the `lzvn_nmatch4` CBMC target proves nmatch4's range. `frama/lzvn_pareto_body.py` (generic body; in progress, not registered) carries the front invariant at the ghost and reads slots through the instance-form generalizer that `frama/ghost_generalization.py` checks; it requires `start_pos == 0`, `end_pos + 8 <= src_end`, `cand_count[x] <= cand_capacity` and candidate lengths in [0, 65536], none of which `lzvn_pareto_run_dp`'s CBMC contract or `lzvn_zopt_build_candidates`'s ensures state yet. At 30 s per goal it proves 2347/2525: callee requires and the state-loop invariants pass; what remains is int32 frame facts after calls (candidate lengths, counts, the ghost slot) and the backtrack loop, where each call that writes an int32 location, even a local such as `dummy_tail`, gives the provers a new int32 memory to see through. Under `-wp-model Typed+ref` (locals off the heap, asserts right after each call) it proves 2365/2520, failing in the same places plus the backtrack loop's invariants and assigns; Typed+ref also emits memory model hypothesis Warnings (`\valid`/`\separated` on the body's own parameters) that the verify gate rejects, so it is not a registrable configuration as is. `lzvn_pareto_insert` also carries a CBMC contract (under `LZVN_OPTIMAL_PROOF`) stating the in-row frame at the ghost slot `lzvn_proof_front_slot`; `frama/lzvn_pareto_insert.py` proves it from the WP contract through the `proof_pareto_insert_cbmc_contract` bridge, with a quantifier-free count step and ghost frame added to the WP contract because the quantified frame never instantiates at the ghost (Z3 and CVC4 time out at 15 minutes on that step alone). WP reads the ghosts as logic constants: no code writes them. `lzvn_match_op_cost` has a CBMC contract (cost in [1, 8M] for tail 0..3 and length 2..65536), proved by the `lzvn_match_op_cost` target. A CBMC proof of `lzvn_pareto_relax_match` with the same ghost exceeded the 24 GB container limit in every variant tried (~2,900 properties, even at zero loop iterations); WP is the tool for it. The k2/k4/k6/generic bodies also need each landing row's count in range at concrete rows, which a single ghost cannot supply; a `__CPROVER_forall` over 65537 rows with symbolic bounds did not finish in three minutes even on a 3-step toy harness. |
| LZVN public API | `crushlzvn_encode_buffer` enforces `crushlzvn_encode_buffer_advanced` across the public and advanced APIs over `encode_block`'s contract, with a mutant for an unchecked short scratch. `crushlzvn_encode_block` proves the strategy dispatch, and `crushlzvn_encode_block_fast`, `_greedy`, `_optimal` and `_optimal_dp` each strategy, for caller or internal scratch with output beside or apart from it. `crushlzvn_params` and `crushlzvn_encode_bound` cover parameters and bounds. | |
| LZFSE params, bounds and scratch | Parameter, scratch, encode-bound and raw-block targets link the real `crushlzvn.c`. `lzfse_encode_init` enforces its contract. Encoder targets build with the shipping table sizes and block limits (`LZFSE_EXACT_FSE`). The parameter and scratch targets also size arbitrary, unvalidated params. | `crushlzfse_params` and `crushlzfse_scratch` fail the coverage gate: they link all of `crushlzvn.c`, whose sizing branches for strategies the LZVN fallback never selects are unreachable here, and the non-optimal early returns of `cand_capacity_for` and `nslots_for` and the clamps in `lzfse_zopt_scratch_size` are unreachable from `crushlzfse_scratch_size`. |
| LZFSE public API | `crushlzfse_encode_buffer` calls the level API at every level, including clamped ones, or the advanced API with the strategy and every params field nondeterministic, with caller scratch of any size or internal scratch, a NULL or sized source up to one byte past the block limit and any output capacity. It composes `encode_block` (`crushlzfse.c`) by its contract: valid params, scratch of `crushlzfse_scratch_size`, separated buffers; writes only dst, the scratch, the stats tally and `*stats_valid`; returns at most `dst_size`. `crushlzfse_encode_block` enforces that contract over every valid params value against the strategies', finish's, the LZVN fallback's and the raw block's contracts. | **`crushlzfse_encode_block` has not completed** (see [LZFSE encode_block cost](#lzfse-encode_block-cost)). The two API targets therefore rest on an unenforced `encode_block` contract. Their coverage fails on the LZVN sizing code linked for the fallback (45 goals) and on 6 LZFSE goals unreachable through the public API (NULL `params` and `out`, and clamps behind validated params). The strategy contracts are weaker than the strategy proofs need (next rows), so whole-encoder safety is not established. |
| LZFSE fast, lazy and optimal | `crushlzfse_encode_base_fast` and `crushlzfse_encode_base_lazy` (CBMC) dispatch to the loop contracts; `frama/lzfse_fast_loop.py` and `frama/lzfse_lazy_loop.py` prove loop progress and `src_literal` bounds on a reduced four-field state. `lzfse_encode_base` composes the optimal steps' CBMC contracts. | **Not proved:** the emit, skip, lazy search/insert/score and backend stubs in the two loop scripts have no enforcing proof, and their `assigns` omit the block arrays and output; the lazy search and insert depend on zeroed tags and cursors below `hash_width`, which no contract carries. `frama/lzfse_run_dp_range.py` proves a hand-written model, not the shipping DP. The optimal steps' CBMC contracts require only valid `s` and `z`, so nothing connects the scratch carving to the Frama-C requires (no bridge for any of the seven encoder external proofs). |
| LZFSE backend | `lzfse_push_match`, `lzfse_backend_match`, `lzfse_backend_literals`, `lzfse_encode_finish` (CBMC), `frama/lzfse_push_lmd.py` and `frama/fse_normalize_freq.py`. | Every writer requires and ensures the block invariant ([LZFSE block invariant](#lzfse-block-invariant)); `frama/fse_normalize_freq.py` proves the frequency normalizer. `frama/lzfse_encode_matches.py` proves `lzfse_encode_matches`, the FSE back end, over any block the invariant allows. Its callees' bodies are proved against the contracts it assumes: `frama/lzfse_fast_encoder_table.py`, `frama/lzfse_table_search.py` and the `lzfse_encode_v1_header` CBMC target. The two WP proofs use the x86-64 entry layout; the `lzfse_fast_encoder_entry` CBMC targets cover both layouts for one step. |
| LZFSE chained | `crushlzfse_encode_buffer_chained` for any params (presets or every field nondeterministic), caller or internal scratch of any size, NULL or present stats with a valid header or arbitrary words, and NULL empty buffers, composing `encode_block` by its contract; `load_seed` for arbitrary stats. | Rests on the unenforced `encode_block` contract (row above), with the same coverage gaps. The seed is never consumed by a proved DP. |
| LZBITMAP framing and APIs | `frama/zbm_frame.py` proves the framing loop (147 goals). `crushlzbitmap_encode_chunk` and `crushlzbitmap_encode_buffer` (CBMC, with allocation failure) and `zbm_compress_single_chunk` prove the chunk and buffer APIs. `zbm_encoder_params`, `zbm_encoder_scratch`, `zbm_encoder_magic`, `zbm_encoder_stored` and `zbm_encode_bound` prove parameters, scratch layout, the stream header, stored fallback and the worst-case envelope. | `zbm_compress_single_chunk` is proved against a model chunk builder (`mock_build_chunk` in its harness) that succeeds, ties, falls back after a partial attempt, or fails. **The shipping row, fast, DP and beam builders are not proved to meet that model.** |
| LZBITMAP shared writers | Period, bitmap and fused metadata writers ([frama/README.md](frama/README.md)); the selector writer at every capacity (`frama/selector_tight.py`); the literal writer with supplied and recomputed totals (`frama/literal_writer.py`, `frama/literal_recompute.py`); the trailing table (`frama/trailing_table.py`); and the ordinary metadata caller that composes them (`frama/build_metadata.py`). About 50 CBMC `zbm_encoder_*` targets prove the leaf helpers these scripts import. | Each writer's preconditions (initialized active fields, period-count shape, zero reserved-key counts, written-count headroom, separated buffers) are not established from the strategy callers. |
| LZBITMAP strategy components | Fast tail producer and loop (`frama/fast_tail.py`, `frama/fast_compose.py`, `frama/tail_counts.py`), fast metadata-2 writer (`frama/fast_meta2.py`), count initialization and folding, block commit and bitmap append, top-table selection, snapshot save and restore, and the trial scorer (`frama/score_trial.py`, `frama/snapshot_values.py`). `zbm_fast_skip` proves the fast loop's skip marker. | The search loops of each strategy and their composition with the writers ([LZBITMAP encoder search](#lzbitmap-encoder-search)). Whole LZBITMAP encoder memory safety is therefore not proved. |
| LZBITMAP search indexes and helpers | `zbm_fast_prepare_index` (fast tier) and `zbm_row_prepare_index` with `zbm_row_index_range` (row tier, which DP and beam also use) rebuild the match index for any source size, chunk position, epoch and table contents. Every insert and clear stays inside `row_tab` or the second row index, which may be its own allocation or caller scratch past the state. `zbm_tab_bits` proves the table-size cap both tiers share. The fast loop's helpers on the portable branch: `zbm_fast_hash8` returns eight buckets inside a table of 2^(32 - `sh`) entries, `zbm_fast_score` reads only at the candidate distances it is given and returns one of them or the period in force, and `zbm_pack8` writes exactly 8 bytes. All seven run on the state as a typed allocation with every field unconstrained. | `memset` is a contract (`proof_memset` in `zbm_encoder_state.h`) that checks the cleared range and leaves the bytes unchanged; safety holds for any table contents. The NEON and SSE variants of the three fast helpers. |

### LZFSE block invariant

`lzfse_encode_matches` indexes its tables with the stored L, M and D values
and writes most of its output without per-byte checks, so its safety rests
on a block invariant, `LZFSE_ENCODE_BLOCK_OK` in `lzfse_internal.h`:

- `n_matches <= LZFSE_MATCHES_PER_BLOCK` and
  `n_literals + 16 <= LZFSE_LITERALS_PER_BLOCK` (the padding loop writes up
  to 3 bytes past `n_literals`);
- for every `i < n_matches`: `l_values[i] <= 315`, `m_values[i] <= 2359`,
  `d_values[i] <= 262139` (`LZFSE_ENCODE_MAX_*_VALUE`).

`lzfse_d_symbol` of a D above 262139 is 64 or more, past `d_occ`, `d_info`
and `d_encoder`; an L or M above its maximum reads past `l_sym_from_value`
or `m_sym_from_value`.

CBMC states the per-entry part at one index, `lzfse_proof_block_index`, a
global every harness leaves nondeterministic and no code writes. A contract
that holds at an arbitrary index holds at every index. CBMC ignores
`__CPROVER_forall` with a symbolic bound, and a constant bound of 10000
exhausted 8 GB even assumption-only.

Proved now, at shipping sizes:

| Target | Proves |
|---|---|
| `frama/lzfse_encode_matches.py` | The shipping `lzfse_encode_matches` for every n_matches <= 10000 and n_literals <= 40000 - 16 under the quantified invariant: every table index, header write and payload write stays in bounds, the literal and LMD payloads stay within `dst_end` (DST_FULL leaves `dst`), and `dst` only advances (2619/2619 goals). The body is proved as five functions composed by contract, each the shipping statements cut out by the script: normalization, header and table building, the literal payload and the LMD payload. Callees are contracts, each proved elsewhere against the same text, which the script imports: `fse_normalize_freq` (above), the table builder and one encoder step (`frama/lzfse_fast_encoder_table.py`), `lzfse_table_search` (`frama/lzfse_table_search.py`), the symbol maps (CBMC `lzfse_l_symbol`, `lzfse_m_symbol`, `lzfse_d_symbol`), `load4` and `store8` (`lzvn_load4`, `lzfse_store8`), the final 8-byte flush as TRUSTED `memcpy`, and byte-based header writers in place of the v2 header cast (`lzfse_encode_v1_freq_table`, `lzfse_encode_v1_state`); `inventory.py` maps each in `WP_MODELS` and checks that the WP-proved contracts are the same text. **Unproved assumption:** the four occurrence-table `memset` calls are models (`proof_zero_l_occ`, `_m_occ`, `_d_occ`, `_literal_occ`) that ensure every entry is zero. That value is C `memset` semantics, beyond the trusted footprint model, and no proof enforces it, so `inventory.py --strict` lists them. `entry_ok_i`, the per-entry table predicate, is declared here without a body or axioms. Trusted facts in `frama/axioms.json`: rsum's definition and frame, `x & 3 == x % 4` and the byte bound of `x & 255`. 4/4 mutants: header check removed, literal or LMD budget lowered (10/8 to 9/8 bytes per literal, 7 to 6 per match), padding to 2 instead of 4. |
| `frama/lzfse_push_lmd.py` | The quantified invariant (every `i < n_matches`) is kept by each push, given the three value ranges and the source bounds its CBMC contract now also requires (`LZFSE_ENCODE_SRC_OK`, L and M within the source); returns OK with `src_literal` advanced by L + M, or DST_FULL with it unchanged (110/110, 4/4 mutants, one storing L + 1). |
| `lzfse_push_match`, `lzfse_backend_match`, `lzfse_backend_literals`, `lzfse_encode_finish` | Each requires and ensures the invariant and discharges it at every call: `push_match` passes values split to the maximums, so its `0 <= pos - ref <= 262139` requires (`LZFSE_ENCODE_MATCH_D_OK`) is what callers establish; `backend_literals` passes D = 1; `finish` requires it of its pending match. Mutants: L or M one past the maximum, D one past the window, and a corruption of entry 1 that only a nondeterministic ghost index catches. |
| `crushlzfse_fast_skip` | The shipping body meets its `frama/lzfse_fast_loop.py` stub: stride in [probed, max_step], status OK or DST_FULL, `src_literal` never decreasing and at most `*ip` (3/3 mutants). |
| `lzfse_encode_base`, `crushlzfse_encode_base_fast`, `crushlzfse_encode_base_lazy` | The dispatchers discharge the invariant into the strategy contracts and carry it out. |
| `frama/fse_normalize_freq.py` | `fse_normalize_freq` and `fse_adjust_freqs`, the shipping bodies at 64, 256 and 1024 states with at most nstates symbols and counts totalling at most 2^32 - 1: the frequencies sum to nstates, every used symbol keeps at least 1, none exceeds nstates, and the adjustment ends by its shift-0 pass (652/652 goals). Trusted: rsum as a prefix sum (zero and step axioms) and its frame and point-update facts, declared in `frama/axioms.json`, and `__builtin_clz` at the three state counts. x >> k as division is a lemma proved with the Bit-Shift tactic. Lemma functions (proved targets) give the prefix bounds and the rescale bound. No mutant is rejected by a refutation: each contract-breaking mutant ends in CVC4 and Z3 timeouts (also at 120 s), so the script lists them under `--trial-mutants` and replay does not run them. |
| `lzfse_encode_symbols` | For every value the invariant allows, the L, M and D symbol indexes its tables, value minus base fits the symbol's extra bits, and the raw bits are at most 8, 11 and 15. |
| `lzfse_fast_encoder_entry`, `_x86` | Through the shipping `fse_init_encoder_table`, `lzfse_fast_encoder_table` and `lzfse_fast_encode`, at 64, 256 and 1024 states, in both entry layouts: for any frequencies summing to at most nstates, one step from a state in [nstates, 2 nstates) emits at most log2(nstates) bits and stays in range. So a literal costs at most 10 bits and a match at most 54 (8 + 6, 11 + 6, 15 + 8), the budgets behind the two unchecked write loops. |
| `frama/lzfse_fast_encoder_table.py` | The shipping `fse_init_encoder_table`, `lzfse_fast_encoder_table` and `lzfse_fast_encode` (x86-64 entry layout) at 64, 256 and 1024 states, for any frequencies summing to at most nstates: every entry of the built table satisfies `entry_ok`, so one step from [n, 2n) emits at most log2(n) bits and stays in [n, 2n) (1201 goals). This is the builder and step contract `frama/lzfse_encode_matches.py` imports. Trusted, in `frama/axioms.json`: rsum's zero and step axioms, and 32-bit unsigned wrap (`wrap32`, `wrap32_neg`), which WP's Cint theory lacks. `__builtin_clz` is a contract on [1, 1024]. Lemma functions (proved targets) give each (n, k) entry and shift fact. 2/2 mutants (k one too small, dstate off by one); `offset += f + 1` only times out here and stays with CBMC's `lzfse_encoder_offset_skips_state`. |
| `frama/lzfse_table_search.py` | The shipping `lzfse_table_search`, `ts_search`, `ts_exact_bits` and `ts_freq_code_bits` against the contract `frama/lzfse_encode_matches.py` imports: every recorded symbol indexes its table, every trial table sums to its state count, so each encoder step stays in range, the body writes only within `ts_sym`, and each table still sums to its state count afterwards (1615 goals). `ts_search`'s two-move loop is cut into `proof_moves` so each move is proved in a small context. It requires `n_literals % 4 == 0` and the block invariant, both of which `lzfse_encode_matches` holds at the call. Callees are contracts: the table builder (`frama/lzfse_fast_encoder_table.py`) and the symbol maps (CBMC `lzfse_l_symbol`, `lzfse_m_symbol`, `lzfse_d_symbol`). Trusted, in `frama/axioms.json`: rsum's zero, step and frame axioms and 32-bit unsigned wrap. **Unproved assumption:** the three `memcpy` calls are models (`proof_copy16`, `proof_copy_entries`) that ensure the destination equals the source. That value is C `memcpy` semantics, beyond the trusted footprint model, and no proof enforces it, so `inventory.py --strict` lists them. 2/2 mutants (a move that does not conserve the sum; literals tallied with an odd count). A D symbol one too large gets no verdict, only timeouts, and is not counted. |
| `lzfse_encode_v1_header` | The shipping `lzfse_encode_v1_freq_table` and `lzfse_encode_v1_state`, built with NDEBUG, for any v1 header whose `literal_bits` and `lmd_bits` are in [-7, 0] (as `fse_out_finish` leaves them): both write only within `sizeof(lzfse_compressed_block_header_v2)` bytes, and the returned size is between the fixed fields and the whole header. The `lzfse_encode_v1_freq_table` and `lzfse_encode_v1_state` targets enforce the exact byte contracts `frama/lzfse_encode_matches.py` assumes, including the state writer's 32-byte frame, with the header beside the output or in its own object. 2/2 mutants (17-bit escape code, writes starting 100 bytes late). |
| `frama/lzfse_fast_emit.py` | The shipping `crushlzfse_fast_emit` in a model with the block arrays: fast-path writes stay inside `l_values`, `m_values`, `d_values` and `literals`, reads stay inside [anchor, mpos + 16), both paths keep the block invariant (`LZFSE_ENCODE_BLOCK_OK` at every index), and both meet the loop scripts' stub (214 goals; 4/4 mutants: literal room, match room, L bound removed, `src_literal`). No mutant with a verdict targets the M bound: removing it leaves only the invariant goal, which times out. `lzfse_backend_match` is its CBMC contract: it may refill the block and keeps the invariant. Beyond the stub it requires the invariant, `s->src` readable and separate from `s`, and `mpos - anchor` within uint32_t; the fast and lazy loop stubs carry `anchor == s->src_literal`, `1 <= rep <= 262139` and the uint32_t bound, and discharge them at the call. |

Open:

1. **Strategy loops.** `crushlzfse_encode_base_fast_impl`,
   `crushlzfse_encode_base_lazy_hw` and `lzfse_zopt_commit` now require and
   ensure the invariant, `LZFSE_ENCODE_DST_IN_RANGE` and
   `LZFSE_ENCODE_KEEPS_AUX`. Their enforcing proofs are the Frama-C loop
   scripts, whose state models have no block arrays, counts or `dst`, so
   those clauses are matched by review. Each step preserves them by its own
   contract (`lzfse_backend_match` and `lzfse_backend_literals`;
   `crushlzfse_fast_emit`, whose WP proof keeps the invariant), so the loop
   argument is an induction over those contracts that no tool checks yet.
2. **Fast loop stubs.** `crushlzfse_fast_skip` enforces its
   `frama/lzfse_fast_loop.py` stub against the shipping body (3/3
   mutants: no stride cap, no `probed` floor, wrong status). It rests on
   the progress clauses now in the backend contracts: `lzfse_push_lmd`,
   `lzfse_push_match`, `lzfse_backend_match` and `lzfse_backend_literals`
   return only OK or DST_FULL, advance `src_literal` by what they consumed
   on OK and leave it on DST_FULL (`LZFSE_ENCODE_ADVANCES`). `push_lmd`'s
   CBMC contract carries the source bounds its WP proof assumes
   (`LZFSE_ENCODE_SRC_OK`, L and M within the source), discharged at every
   CBMC caller; matches passed down must fit the source
   (`LZFSE_ENCODE_MATCH_FITS`). `crushlzfse_fast_emit` meets its stub
   (`frama/lzfse_fast_emit.py`, above); the CBMC target of it did not
   leave SSA conversion and is not registered. The
   lazy and zopt stubs (`lzfse_lazy_loop.py`, `lzfse_zopt_commit.py`)
   assign only `s->dst` and `s->src_literal` in models without the block
   arrays.
3. **`ts_sym`.** `lzfse_table_search` writes 3 x 10000 bytes through
   `zopt->ts_sym`. No CBMC contract states that buffer's validity:
   `LZFSE_ENCODE_AUX_OK` cannot, because the strategy contracts havoc
   `*zopt` and a validity clause on the havocked pointer fails as a
   pointer-primitive check even in assumed ensures. `frama/lzfse_encode_matches.py`
   requires it of `lzfse_encode_matches` and `lzfse_table_search`, and
   `frama/lzfse_table_search.py` proves the body writes only within it.
4. **Empty output.** `encode_checked` returns 0 for a NULL or empty
   `dst` before any strategy runs, and `encode_block` requires a non-NULL
   `dst` of nonzero size. The fast strategy's call-site checks in
   `crushlzfse_encode_block`, including the `LZFSE_ENCODE_DST_OK` requires
   that failed with `dst == NULL`, now pass (`--property` run on the
   instrumented goto, 297 s).

### LZFSE encode_block cost

Measured with CBMC 6.11.0; "blows up" means killed in propositional
reduction at the stated cap, after symbolic execution of about 26,500 steps.

- **Constant-size scratch.** When the scratch size is a constant (params
  fixed), CBMC spends about one variable per scratch bit per havocked
  version of the object, under `--arrays-uf-always`, `--arrays-uf-never`,
  `--refine-arrays` or the default. A 20-line model (a state struct carved
  from one `malloc`, one havoc) takes 45k variables at 1 KB and 2.6M at
  160 KB. The pre-contract API harness (3f8ed1b, one fast configuration)
  passes at 2.0M variables in the reduced `LZFSE_PROOF` layout, 13.2M with
  200 KB of padding added to its scratch, and blows up at 10 GB with
  `LZFSE_EXACT_FSE` (160 KB state). The same model with a symbolic size
  takes 26k variables at 160 KB.
- **Symbolic-size scratch.** `crushlzfse_encode_block` with one fast
  configuration and symbolic slack on the scratch still blows up at 10 GB,
  in the reduced layout too, and with `encode_block` inlined rather than
  enforced. So the state size is not the cause there. Restricting the
  all-params target to the properties of the fast strategy's call site
  passes in 3 GB; the properties of `lzfse_encode_finish`, `encode_block`
  itself or the optimal call site, which follow a strategy contract's havoc
  of `object_whole(s)`, each blow up at 6 GB.
- **Property bisect (current contracts).** The whole target is killed at
  24 GB in propositional reduction (26,666 steps, 1,666 VCCs after
  simplification). Run on its instrumented goto with `--property` groups
  and `--slice-formula` at 20 GB: the fast strategy's call-site checks,
  which precede any strategy havoc, finish in 100 s (and fail, see
  below); `lzfse_encode_finish`'s checks are killed at 260 s,
  `encode_block`'s own at 170 s, the lazy strategy's time out at 15
  minutes. `lzfse_encode_finish`'s `rw_ok(s, sizeof *s)` requires alone,
  a single property, is killed at 292 s. So the cost is not in what any
  later check reads: it is in the path after the first strategy contract
  returns (the havoc of `object_whole(s)` and the assumed ensures over the
  160 KB state), which every later property depends on. Narrower strategy
  assigns would have to be enforced by the strategy proofs, which are the
  Frama-C loop scripts with reduced state models (block invariant, item
  2), so that fix is not available yet.
- **Contract failures found by the bisect, both fixed.**
  `crushlzfse_encode_base_fast`'s `LZFSE_ENCODE_DST_OK` requires failed at
  its call in `encode_block` with `dst == NULL`, `dst_size == 0` (block
  invariant, item 5). Its `LZFSE_ENCODE_BLOCK_OK` requires failed because
  the harness's `memset` stub kept no contents, so the cleared counts were
  arbitrary; clears of at most 1 KB now use the real `memset`.
- **Contract fix found on the way.** `encode_block`'s write frame for `dst`
  was conditioned on `dst_size != 0`, while each strategy's frame includes
  `object_whole(dst_begin)` whenever it is non-NULL. A zero-length non-NULL
  `dst` (a trace with `malloc(0)`) failed the inclusion check. The frame is
  now `dst != NULL: object_upto(dst, dst_size)`, which grants no extra bytes.

A NULL `src` with `src_size == 0` is allowed by the public contract. The
raw-block fallback would then call `memcpy(p, NULL, 0)`, undefined in C17.
It is not reached in practice: empty input makes every strategy emit the
4-byte end-of-stream block, so the raw block (12 bytes) never wins. A
counting `memcpy` shim saw no NULL-source call over levels -10 to 20 and
`dst_size` 0 to 64 (and saw the raw path's calls for a 1-byte input). The
proofs do not exclude it, since the strategy contracts allow a failing
status.

### LZBITMAP encoder search

The search loops are not proved. What each one needs:

- **Fast block loop** (`zbm_fast_loop_w`, and the dispatcher `zbm_fast_loop`).
  The safety argument is local: every candidate distance is clamped to
  [8, min(position, 65535)] before any load, buckets come from
  `zbm_fast_hash8`, and each block advances the literal and period-byte
  cursors by at most 8 and 2 bytes. CBMC 6.11 does not finish a contract
  proof of the loop on the full state. Stores through pointers into the
  1.4 MiB state (period bytes into `meta_scratch`, staged literals into
  `row_tab`) and the candidate loads from `row_tab` each keep SSA conversion
  from finishing within a 40 GiB cap. Uninterpreted-function arrays, which
  would avoid that, abort on the state's nested `best` snapshot
  (`arrays.cpp`: "unexpected array expression: member with 'member'").
- **Fast builder** (`zbm_build_compressed_chunk_fast`). Needs the loop's
  contract, and `zbm_build_metadata_fast` additionally needs each
  `key_usecnts` entry to equal the number of blocks the loop stored with that
  key, which is a counting invariant, not a bounds one.
- **Row block loop** (`zbm_build_compressed_chunk_row`). The per-block
  deciders run to about 550 lines with many inner loops, and
  `zbm_score_and_commit_candidates` and `zbm_read_needle` have no contracts.
- **DP** (`zbm_decide_chunk_dp`). Its later passes load `curr - p` for every
  recorded candidate without a check. That is safe only because the seeding
  pass records candidates in [8, block position], an invariant over the
  candidate table's cost-byte encoding that no contract states yet.
- **Beam** (`zbm_build_compressed_chunk_beam`). Reuses the DP candidate
  table and needs the same invariant.

`zbm_compress_single_chunk` therefore stays proved against
`mock_build_chunk`.

LZBITMAP encoder helpers with exact-value proofs: `zbm_diff_bitmap_correct`,
`zbm_pack8_correct`, `zbm_encoder_nibbles_correct`,
`zbm_encoder_vector_nibbles_correct`, `zbm_encoder_key` and the
`*_values` targets. These compare the shipping code with an independent
model for every input in a finite domain.

The LZBITMAP encoder search loops and the Rust encoder entry points have
been source reviewed and are fuzzed. Review and fuzzing do not close the proof
obligations above.
