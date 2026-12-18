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

**Integration state (2026-12-11, branch `proofs/integration`).** Everything below was merged from five workstreams and re-run on the merged tree in the pinned images: the LZFSE zopt, emit, fast-loop, lazy-loop, `encode_matches` and `push_lmd` Frama-C scripts, the LZVN Pareto and DP-helper scripts, `fast_builder.py`, the four builder bridges (186, 159, 204 and 218 obligations, lock regenerated because the goal names moved), and the CBMC targets `lzfse_encode_base`, `crushlzfse_encode_base_fast`, `_lazy`, `write_uncompressed_block`, `zbm_compress_single_chunk_row`, `_fast` and `_beam`, `crushlzbitmap_encode_chunk`, `lzvn_encode_optimal_buffer_pareto` and `zbm_carve_layout` (all CBMC gates, including coverage, passed). Not re-run on the merged tree: `zbm_compress_single_chunk_dp`, `zbm_compress_loop_*`, the Frama-C mutant runs, and the LZBITMAP scripts other than `fast_builder.py` and the bridges (their per-script state comes from the `proofs/lzbitmap` branch). Whole-encoder memory safety is **not** established for any of the three codecs. What blocks it, in short: LZFSE: the optimal DP bodies (`zopt_backtrack` walk 197/203 (round 2), `zopt_dp_forward` partial, the `run_dp_range` shell) and `crushlzfse_encode_block` (CBMC never completes, so the public API targets rest on an unenforced contract); LZVN: the four Pareto forward-pass bodies (no proof), so `lzvn_pareto_run_dp`'s contract is unenforced; LZBITMAP: the row, DP and beam builder and loop proofs (`row_chunk` (partial, see its row), `dp`, `beam`, `fast_loop`, `row_*` not passing) and `crushlzbitmap_encode_buffer` (CBMC does not finish). Scripts that do not pass every gate are in-progress in `frama/registry.py`, never counted as proofs. Encoder output is byte-identical to `main` and throughput is within noise at every level measured (see `docs/proof-integration-bench.md`). **Round 2 (same day)** narrowed four open items without closing any: `zopt_bt_walk` 197/203 with three new locked helper proofs (`zopt_bt_row`, `zopt_bt_best`, `zopt_bt_prev`; csrc: three cold inline helpers, asm opcode-identical), `row_chunk` 1017/1027 (three goals left), `beam_select` 615/616, and the LZVN generic forward body at 2096 proved / 198 prover timeouts (a lower bound; no frame fix found within the shipping text). Re-verified on the merged tree: the LZFSE zopt, fast, lazy and emit scripts, `build_metadata`, `literal_writer`, `literal_recompute`, `fast_builder` and the four builder bridges, and CBMC `lzfse_encode_base`, `crushlzfse_encode_base_fast` and `_lazy`. **Round 3 (2026-12-18, final; proof work has stopped)** promoted `lz4_frame` and `zbm_cbmc_models` to passing, proved and locked `selector_wide`, `row_chunk`, `dp_row`, `beam_select`, `beam_trials`, `beam_decide` and the `zopt_backtrack` shell, and regenerated the `fast_builder` and builder-bridge locks, whose goal parts were renumbered when round 2 strengthened the callee contracts they discharge (every goal proved; no clause weakened). Still open: `beam_builder` 2052/2053, `zopt_bt_walk` 567/569, and four mutants (`selector_wide` and `selector_tight` `vector_overrun`, `fast_builder` `meta_no_room_check`, `row_chunk` `row_chunk_no_short_first`) whose goals only time out, even at 600 s (`selector_tight` and `fast_builder` already had this gap on `main`).

| Area | Proved | Trusted or not covered |
|---|---|---|
| LZ4 wrapper | Header, alignment, query and API targets; `lz4_encode_allocation` proves allocation, scratch alignment and the encode contract. `frama/lz4_frame.py` proves the shipping framing loop (899 goals, goal-locked; the no-capacity, no-progress and header-overrun mutants are rejected). | The upstream LZ4 compressor. |
| LZVN emitters and greedy | `frama/lzvn_literal.py` and `frama/lzvn_match.py` prove the native literal and generic match emitters over all supported lengths, with CBMC footprint targets for their loads, stores and wide copies. `frama/lzvn_greedy_loop.py` proves the shipping greedy loop and its seven native width wrappers (1,356 goals) and, through `proof_greedy_wide_cbmc_contract`, the CBMC contract callers replace it with; the step it calls is declared with the CBMC step contract. `lzvn_encode_greedy_wide_buffer`, `lzvn_encode_literal_only_buffer` and the end-marker target pass CBMC. `crushlzvn_scratch` proves the greedy history arrays and the optimal parse's arrays are ordered, disjoint ranges of one scratch allocation. | |
| Match extension | `match_extend` (`lzfse_internal.h`) is proved on each shipping body: the portable scalar loop (`lzvn_match_extend`), DUAL64 on arm64 (`lzvn_match_extend_dual64`) and SSE2 on x86-64 (`lzvn_match_extend_sse2`, intrinsics through the validated SSE models). Each terminates and reads within `max_length + 7` bytes of both inputs. The contract requires `max_length <= UINT32_MAX - 16`: above it the SIMD loop test `length + 16 <= max_length` wraps and the loop does not end. The CBMC targets that replace it (`lzvn_find_matchN`, `crushlzfse_fast_find`, `crushlzfse_fast_best`) prove their calls meet it. | `frama/lzfse_lazy_loop.py` declares `match_extend` without the bound. Calls in `bt_match.h`, `lzfse_encode_base.c` and `lzvn_rep_extend` are bounded by a constant or the block size on reading, not by a replacing proof. |
| LZVN fast | `lzvn_encode_fast_buffer` (CBMC). `frama/lzvn_fast_loop.py` proves the shipping fast loop across all 14 modes (133 goals) and, through `proof_fast_impl_cbmc_contract`, the CBMC contract callers replace it with; emitters are declared with their CBMC contracts. `crushlzfse_fast_find`, `lzvn_fast_skip_step`, `frama/lzvn_fast_back.py` and `frama/lzvn_fast_best.py` prove its search helpers. | The fast loop's calls to `crushlzfse_fast_find`, `crushlzfse_fast_index_match`, `lzvn_fast_skip_step` and `store8` use hand-written ACSL contracts; the CBMC targets for those helpers assert geometry but declare no contract to translate. |
| LZVN optimal | `lzvn_encode_optimal_buffer_pareto` (CBMC) composes four callee contracts. Its own contract states the array layout the shipping initializers carve (`LZVN_ZOPT_LAYOUT_OK`, `LZVN_PARETO_LAYOUT_OK`) and writes only those footprints, so output may sit beside the arrays in one allocation. The two headers are separate objects at offset 0: `encode_block_optimal_dp` keeps them on its stack, and `crushlzvn_encode_block_optimal_dp` proves it establishes the requires. **What the entry point now assumes of the callees is only what a Frama-C proof of the shipping body establishes.** (1) `lzvn_pareto_total_cost` returns -1 for an empty or out-of-range row and a cost outside [0, 1,000,000], else the minimum; `frama/lzvn_pareto_total_cost.py` proves the CBMC contract (`ensures -1 <= result <= 1000000`), translated, through the wrapper `proof_pareto_total_cost_cbmc_contract` (73 goals, 4 mutants rejected). (2) `lzvn_zopt_commit` takes `end_pos` and checks every tuple before using it: run inside `[cursor, end_pos]`, distance in [1, 65535], and an M of 1 or 2 only as the repeat `emit()` can encode; it also checks `n_tuples <= max_tuples`. `frama/lzvn_zopt_commit.py` proves the CBMC contract itself, translated clause by clause and attached to the shipping body (197 goals, 7 mutants rejected, one per check), with `emit` and `emit_literal` under their bridged CBMC contracts; the tuple arrays are only required to be readable, so nothing is assumed of the DP's output. (3) `lzvn_pareto_backtrack` (new, the shared tail of the four DP bodies) range-checks every link it follows and is proved by `frama/lzvn_pareto_backtrack.py` (296 goals; 4 mutants rejected: no tuple-count limit, no source range check, no `src_slot` check, no end-row count check; the check on `cursor` and `slot` after each step has no rejected mutant, since removing it or loosening it by one leaves the provers only Timeout and Failed verdicts, so that check is proved safe but not mutation-tested) to read and write only inside the table and the tuple arrays, for any table content. (4) `frama/lzvn_zopt_build_candidates.py` bridges its CBMC footprint contract (wrapper `proof_build_candidates_cbmc_contract`; 971 goals, 3 mutants rejected). The entry point's CBMC proof passes on this tree against these contracts (`run.sh lzvn_encode_optimal_buffer_pareto`: 27 goals in scope, all covered, 1719 s solver time). Two new `run.sh` mutants cover the entry's own checks: `lzvn_optimal_no_tuple_count_check` (caught as an out-of-bounds read of `z->tup_M[n_tuples - 1]`) and `lzvn_optimal_no_last_run_check` (caught as a signed overflow in the cost of the trailing literals). The older mutant `lzvn_optimal_no_dp_check` (ignore the DP's return code) is removed: on this tree it is no longer caught, and rightly so, because the entry validates `n_tuples`, the last run, the end-row cost and every committed tuple itself, so the return code is no longer needed for memory safety (it is kept as an early exit). `frama/lzvn_pareto_run_dp.py` proves the dispatcher (242 goals, 3 mutants rejected) against the bodies' contracts. `lzvn_pareto_insert` is proved in both tools. | **The optimal tier is not closed: the forward pass of `lzvn_pareto_run_dp_k2`, `_k4`, `_k6` and `_generic` has no proof.** `lzvn_pareto_run_dp`'s CBMC contract (requires the layout, `start_pos == 0`, `end_pos + 8 <= src_end`; assigns the table and tuple footprints; returns 0 or 1) is therefore not enforced by any proof, and the entry point's CBMC proof rests on it. The entry point no longer relies on any DP output invariant (`n_tuples`, the last literal run and the end row's costs are checked in the shipping code), so what is unenforced is the DP's footprint and its reads of the table and the candidate menu. A proof of the forward pass additionally needs facts nothing establishes yet: `cand_count[x] <= cand_capacity` (`frama/lzvn_zopt_build_candidates.py` proves it, but the CBMC contract it bridges states only the footprint, because a `__CPROVER_forall` over the count array in a replaced contract did not finish in earlier attempts) and candidate lengths in [0, 65536] (`bt_insert_find` keeps a hand-written contract with no proof, in both LZVN and LZFSE). The DP bodies are bodiless in `frama/lzvn_pareto_run_dp.py`. `frama/lzvn_pareto_body.py` (in progress, not registered) is the generic forward pass over the shipping text with the backtrack cut out as a call to the proved `lzvn_pareto_backtrack`: it parses and type-checks under Frama-C, but it is NOT proved. A round-2 run on this tree (`-wp-split`, 20 s goal timeout via `LZVN_BODY_TIMEOUT=20`, 3 jobs, stopped by hand after about 80 minutes, before the last goals) had 2096 goals Valid and 198 Failed (all Timeout in both provers, none Invalid); the earlier "461 Valid, 11 Failed" was a partial queue and is not a count of this script. Every failure is a frame fact after a call: `cand_len` still in [0, 65536] (the `\forall x, k` invariant, assert/invariant after each `lzvn_rep_extend`/relax/insert call and at loop entry), `p->count` ranges, the ghost-slot front invariant, the run-start slot bound, the callee `assigns`/`loop assigns` goals, and the `lzvn_pareto_backtrack` requires (its `\forall` count and `\valid` clauses). The printed goal shows why: each call or loop adds a `havoc` of the one int32 memory over its assigns range, and the provers must show the range does not hit `z->cand_len` (a pointer loaded from memory, separated only by the requires' `\separated` list) inside a context of several hundred `Let` bindings; they time out rather than refute. No frame fix was found in the time available. The k2/k4/k6 bodies were not attempted: they inline insert and relax three times each, so the same frame work applies to a much larger text. `ghost_generalization.py` therefore still reports that `lzvn_pareto_run_dp_generic`, `_k2`, `_k4` and `_k6` are in FAMILY_PROVED but no family script proves them; that failure is true and stays until these bodies are proved. The last complete run, before the backtrack was cut out, proved 2347/2525 goals at a 30 s goal timeout; the part that remains was the int32 frame facts after calls (candidate lengths, counts, the ghost slot), which each call that writes an int32 location, even a local such as `dummy_tail`, makes the provers see through anew, and under `-wp-model Typed+ref` 2365/2520 with memory-model hypothesis Warnings the verify gate rejects. The backtrack loop, the other area still failing there, is now outside this script and proved on its own. The k2/k4/k6 bodies are macro instantiations that carry their own inlined insert and relax code and have no script. `frama/lzvn_pareto_acsl_common.py` states the front invariant the forward pass must keep and the `lzvn_pareto_insert` contract it relies on (proved by `frama/lzvn_pareto_insert.py`: result slot holds the inserted state, other slots of the row keep their values, and slots outside the row, counts and worst costs at other positions are unchanged, stated by flat slot index); `frama/lzvn_pareto_relax.py` proves `lzvn_pareto_relax_match` keeps the front invariant at a ghost slot (`lzvn_proof_front_pos`, `lzvn_proof_front_slot`, logic constants, so the result holds for every slot), keeps landing-row counts within capacity and only grows counts (423/423; the window-past-end mutant is rejected; no-patch, wrong-src_slot and patch-next-slot mutants each fail only their target assertion, but stay unrejected: a WP run on that assertion alone gives CVC4 Timeout at 15 minutes and Z3 Failed (unknown error), never Invalid, so the mutant gate does not count them). It calls insert under a subset of its proved WP contract (same requires and assigns, verbatim ensures, checked by the script) and row arithmetic through two ghost lemma functions (`lzvn_proof_row_apart`, `lzvn_proof_rows_within`), whose ensures WP proves and which add a fact at one call site; quantified lemmas made every goal in the function time out. Relax has no CBMC contract, so `inventory.py --strict` lists its WP proof under external proofs without a bridge. `frama/lzvn_dp_helpers.py` proves `lzvn_literal_prefix_cost` and `lzvn_rep_extend` (498/498, both mutants rejected) and the `lzvn_nmatch4` CBMC target proves nmatch4's range. `lzvn_pareto_insert` also carries a CBMC contract (under `LZVN_OPTIMAL_PROOF`) stating the in-row frame at the ghost slot; `frama/lzvn_pareto_insert.py` proves it through the `proof_pareto_insert_cbmc_contract` bridge, with a quantifier-free count step and ghost frame added to the WP contract because the quantified frame never instantiates at the ghost (Z3 and CVC4 time out at 15 minutes on that step alone). `lzvn_match_op_cost` has a CBMC contract (cost in [1, 8M] for tail 0..3 and length 2..65536), proved by the `lzvn_match_op_cost` target. A CBMC proof of `lzvn_pareto_relax_match` with the same ghost exceeded the 24 GB container limit in every variant tried (~2,900 properties, even at zero loop iterations); WP is the tool for it. The forward pass also needs each landing row's count in range at concrete rows, which a single ghost cannot supply; a `__CPROVER_forall` over 65537 rows with symbolic bounds did not finish in three minutes even on a 3-step toy harness. **The M == 2 repeat is not a hole.** The DP emits repeat matches of length 2 at the previous distance (`LZVN_ZOPT_MIN_REPEAT_MATCH_LEN`), `emit()`'s contract admits them (`M >= 3 || (M == 2 && D == D_prev && (L % 271 == 0 || L % 271 > 3))`, which `frama/lzvn_match.py` proves) and the commit script's tuple requires and `emit` stub already admitted them (translated from the same CBMC contract): the earlier statement here that they still demanded `M >= 3` was stale. The condition is about encoding, not memory: with a 1..3 byte literal tail `emit()` writes a garbage opcode of the same length, so neither the cost check nor memory safety would notice it. `lzvn_zopt_commit` now rejects such a tuple (regression test `crushlzvn_commit_validation_test.c`). The previous commit proof also assumed `src` readable for `n_tuples * 65536 + 8` bytes, which the entry point's contract does not grant; the `end_pos` check replaces it. |
| LZVN public API | `crushlzvn_encode_buffer` enforces `crushlzvn_encode_buffer_advanced` across the public and advanced APIs over `encode_block`'s contract, with a mutant for an unchecked short scratch. `crushlzvn_encode_block` proves the strategy dispatch, and `crushlzvn_encode_block_fast`, `_greedy`, `_optimal` and `_optimal_dp` each strategy, for caller or internal scratch with output beside or apart from it. `crushlzvn_params` and `crushlzvn_encode_bound` cover parameters and bounds. | |
| LZFSE params, bounds and scratch | Parameter, scratch, encode-bound and raw-block targets link the real `crushlzvn.c`. `lzfse_encode_init` enforces its contract. Encoder targets build with the shipping table sizes and block limits (`LZFSE_EXACT_FSE`). The parameter and scratch targets also size arbitrary, unvalidated params. | `crushlzfse_params` and `crushlzfse_scratch` fail the coverage gate: they link all of `crushlzvn.c`, whose sizing branches for strategies the LZVN fallback never selects are unreachable here, and the non-optimal early returns of `cand_capacity_for` and `nslots_for` and the clamps in `lzfse_zopt_scratch_size` are unreachable from `crushlzfse_scratch_size`. |
| LZFSE public API | `crushlzfse_encode_buffer` calls the level API at every level, including clamped ones, or the advanced API with the strategy and every params field nondeterministic, with caller scratch of any size or internal scratch, a NULL or sized source up to one byte past the block limit and any output capacity. It composes `encode_block` (`crushlzfse.c`) by its contract: valid params, scratch of `crushlzfse_scratch_size`, separated buffers; writes only dst, the scratch, the stats tally and `*stats_valid`; returns at most `dst_size`. `crushlzfse_encode_block` enforces that contract over every valid params value against the strategies', finish's, the LZVN fallback's and the raw block's contracts. | **`crushlzfse_encode_block` has not completed** (see [LZFSE encode_block cost](#lzfse-encode_block-cost)). The two API targets therefore rest on an unenforced `encode_block` contract. Their coverage fails on the LZVN sizing code linked for the fallback (45 goals) and on 6 LZFSE goals unreachable through the public API (NULL `params` and `out`, and clamps behind validated params). The strategy contracts now require what their WP proofs assume (next rows), but `encode_block` still does not complete, so whole-encoder safety is not established. |
| LZFSE fast, lazy and optimal | `crushlzfse_encode_base_fast` and `crushlzfse_encode_base_lazy` (CBMC) dispatch to the loop contracts. `frama/lzfse_fast_loop.py` proves the shipping fast loop on the real encoder state (137 obligations, 119 goals): every field of `lzfse_encoder_state` including the three value arrays and the literal array, the output range and the stats words. The loop invariants carry `SRC_OK`, `DST_OK`, `AUX_OK`, the block invariant (the counts and the quantified values as separate invariants), `DST_IN_RANGE` and the literal cursor bounds; the loop's `assigns` are the state fields, the arrays, the output bytes and the tables. Its `crushlzfse_fast_emit` stub is the same ACSL text `frama/lzfse_fast_emit.py` proves on the shipping body (now on the real state: 261 obligations, 250 goals, 4/4 mutants rejected), and its `lzfse_backend_match` and `lzfse_backend_literals` stubs state the CBMC contracts' requires, ensures and frame clause by clause. `lzfse_encode_base` composes the optimal steps' CBMC contracts. | **Lazy loop on the real state: proved, 323 obligations (276 goals, 47 smoke tests).** `frama/lzfse_lazy_loop.py` proves the shipping lazy loop on the real encoder state, with the same invariants and frame as the fast loop. The one goal that had resisted (`loop_assigns_part02`, 400 s timeouts) was the loop's `assigns` check of the search and insert callees, whose frames are sized `1 << (32 - hash_shift)` while the loop clauses said `1 << hash_bits`; the provers could not equate the two. Writing the loop assigns in the callees' terms closed it in seconds (the per-loop assigns, not the function contract's, changed). The earlier reduced four-field model is retired. **Not proved:** the lazy search, insert and score stubs, `match_extend` and `load4` have no enforcing proof, and the lazy search and insert depend on zeroed tags and cursors below `hash_width` and on every tagged slot holding an earlier position, an invariant no contract carries (the search reads `hist_pos` at a slot chosen by a tag mask, so it needs the table invariant quantified, and `row_hash.h`'s rotate and mask arithmetic as bit-vector facts). The fast loop's `crushlzfse_fast_skip`, `_find` and `_index_match` stubs are the CBMC contracts written as ACSL, matched by review (the CBMC ghost block index against the WP quantifier, the same argument as the block invariant). `frama/lzfse_run_dp_range.py` is a hand-written model of the iteration loop, not the shipping `run_dp_range`: its function bodies are not substrings of the shipping text (the extraction gate fails), it has no goal-lock entry, and it is now registered as in-progress, so the earlier "229/229" claim is withdrawn; the shipping DP is now three helpers (see the optimal-DP rows below) and the shell proof `frama/lzfse_run_dp_range_shell.py` does not parse yet (its predicates are undefined), so `run_dp_range`'s own loop (best-iteration copy, `max_tuples` bound, termination) has no proof on the shipping text. The optimal steps' CBMC contracts now require `LZFSE_ZOPT_LAYOUT_OK(z)` (`lzfse_zopt.h`: every array region follows the previous one inside one allocation, at the lengths `lzfse_zopt_scratch_size` uses) and the layout fields are kept (`LZFSE_ZOPT_KEEPS_LAYOUT`), plus range requires (`start <= end <= src_end <= block size`, `search_end + 8 <= src_end`, `cstride == cand_capacity`, `1 <= max_live_buckets <= dp_nslots`, `tuple_tax` range) at each call. The `lzfse_encode_base` target (`lzfse_base.c`) now builds `z` as an arbitrary nondeterministic scratch that satisfies `LZFSE_ZOPT_LAYOUT_OK` inside one `malloc`, so those requires are checked at every `run_dp_range`, build_candidates, find_splits and commit call: 814 s, 10.9 M variables, 14 GiB, 22 of 24 branch goals covered and 2 allowlisted (the two `cand_capacity` clamps cannot fire under the layout). **The layout is assumed there, not proved from the carving:** the CBMC target `lzfse_zopt_carve` that should show `lzfse_zopt_scratch_init` establishes `LZFSE_ZOPT_LAYOUT_OK` is written (`lzfse_zopt_carve.c`) but unregistered: CBMC was killed in propositional reduction at 14 GiB with symbolic arguments, and at 6 GiB with every argument concrete and only trivial assertions, so the cause is the harness shape (a symbolic-pointer carve inside one malloc), not the assertions. The Frama-C requires of the DP scripts are written as expanded clauses that state the same regions (\valid per array; \separated within each element-type group) and are matched to `LZFSE_ZOPT_LAYOUT_OK` by review only. **No mutant of the fast loop is rejected by a refutation:** with the quantified block invariant in every context, the four that finished (no progress, emit status ignored, a corrupted `n_literals`, a corrupted value) leave their goals open with prover timeouts only, and a fifth (corrupted `dst`) did not finish, so they sit under `--trial-mutants` and replay does not run them. The lazy loop has the same `--trial-mutants` flag and its mutants were not run. The emit script's four mutants are real: rerun after the `BLOCK_COUNTS`/`BLOCK_VALUES` split, 4/4 rejected. |
| LZFSE backend | `lzfse_push_match`, `lzfse_backend_match`, `lzfse_backend_literals`, `lzfse_encode_finish` (CBMC), `frama/lzfse_push_lmd.py` and `frama/fse_normalize_freq.py`. | Every writer requires and ensures the block invariant ([LZFSE block invariant](#lzfse-block-invariant)); `frama/fse_normalize_freq.py` proves the frequency normalizer. `frama/lzfse_encode_matches.py` proves `lzfse_encode_matches`, the FSE back end, over any block the invariant allows. Its callees' bodies are proved against the contracts it assumes: `frama/lzfse_fast_encoder_table.py`, `frama/lzfse_table_search.py` and the `lzfse_encode_v1_header` CBMC target. The two WP proofs use the x86-64 entry layout; the `lzfse_fast_encoder_entry` CBMC targets cover both layouts for one step. |
| LZFSE chained | `crushlzfse_encode_buffer_chained` for any params (presets or every field nondeterministic), caller or internal scratch of any size, NULL or present stats with a valid header or arbitrary words, and NULL empty buffers, composing `encode_block` by its contract; `load_seed` for arbitrary stats. | Rests on the unenforced `encode_block` contract (row above), with the same coverage gaps. The seed is never consumed by a proved DP. |
| LZBITMAP framing and APIs | `frama/zbm_frame.py` proves the framing loop (146 goals, passing every gate on the current tree). It proves a declared slice of `zbm_compress_generic` (setup and chunk loop; the shipping `fail:` label only releases the state) with the magic writer and the chunk driver called through their contracts. The magic writer's contract is the CBMC `zbm_encoder_magic` one: it fails with `ZBM_INVAL` exactly when the destination holds fewer than `ZBM_MAGIC_SZ` bytes, so the early return is live. `zbm_encoder_params`, `zbm_encoder_scratch`, `zbm_encoder_magic`, `zbm_encoder_stored` and `zbm_encode_bound` prove parameters, scratch layout, the stream header, stored fallback and the worst-case envelope. `zbm_compress_single_chunk_row`, `_fast`, `_dp` and `_beam` (CBMC) prove the single-chunk glue (header, range check, state advance) with the strategy's real builder replaced by its contract. `zbm_compress_loop_row` and `_fast` (CBMC, caller scratch only) prove `zbm_compress_generic`'s chunk loop contract and its call-site requires with `zbm_compress_single_chunk` replaced by its contract. `crushlzbitmap_encode_chunk` (CBMC, with allocation failure, every strategy) proves the chunk API and, at its call, that `zbm_state_begin` establishes every precondition of the DP and beam builders (`ZBM_DP_CARVE_OK`, `ZBM_BEAM_CARVE_OK`). `zbm_carve_layout` (CBMC) checks the carve geometry and the typed ranges the Frama-C builder bridge assumes, on the shipping `zbm_state_begin`. | **Partial: the chain is not closed.** `crushlzbitmap_encode_buffer` (the public API over every strategy at once) does not finish (killed at 12 and 15 GiB), so the NULL and too-small scratch arms of `zbm_compress_generic` and a NULL destination are checked by no target. `zbm_compress_loop_dp` and `_beam` have not been run. Each of `_dp` and `_beam` ran main and reachability in one run; their coverage gate passed in a separate coverage-only run once the allowlist entries were written. The glue is strategy-independent and the four builders share one `ZBM_BUILDER_ENSURES`. `_dp` needs 21 GiB and 34 minutes, `_beam` 22 GiB and 22 minutes (40 GiB cap); the full gate chain has not been repeated end to end for either. Whole-encoder memory safety is not proved. **Builder bodies:** the CBMC callers replace each builder by its contract, and `frama/zbm_builder_bridge.py` proves each Frama-C builder contract implies it. That only counts once the builder body proofs pass: `fast_builder.py` passes with a goal lock, but `row_chunk.py` (partial, 3 goals unproved in the targeted runs; see its row), `dp.py` and `beam.py` do not pass yet (see [LZBITMAP Frama-C scripts](#lzbitmap-frama-c-scripts)), so for the row, DP and beam builders the contract is bridged but not yet enforced by a passing proof. |
| LZBITMAP shared writers | Passing every `wp_common.verify` gate on the current tree, each with a goal-lock entry: period, bitmap and fused metadata writers (`period_metadata.py`, `bitmap_metadata.py`, `fused_metadata.py`, [frama/README.md](frama/README.md)); the selector budget, preflight and step lemmas (`selector_budget.py`, `selector_preflight.py`, `selector_steps.py`); the literal writer with supplied and recomputed totals (`literal_writer.py`, `literal_recompute.py`), the literal row and totals (`literal_row.py`, `literal_totals.py`); the trailing table (`trailing_table.py`); the table category and tail counts (`table_category.py`, `tail_counts.py`); and the ordinary metadata caller that composes them (`build_metadata.py`). About 50 CBMC `zbm_encoder_*` targets prove the leaf helpers these scripts import. See [LZBITMAP Frama-C scripts](#lzbitmap-frama-c-scripts) for the per-script table, the scripts that do not yet pass, and what each rewrite of a shipping function relies on. | Each writer's preconditions (initialized active fields, period-count shape, zero reserved-key counts, written-count headroom, separated buffers, and for `zbm_score_trial` a valid in-bounds `dest`/`dest_end` pair) are not established from the strategy callers. `selector_tight.py`, `selector_wide.py`, `metadata_selectors.py` and `metadata_bounds.py` are listed in the per-script table with their current state. |
| LZBITMAP strategy components | Passing every gate, each with a goal-lock entry: fast tail producer and loop composition (`frama/fast_tail.py`, `frama/fast_compose.py`), fast metadata-2 writer (`frama/fast_meta2.py`, three variants), count initialization and folding (`count_init.py`, `fold_values.py`), block commit and bitmap append (`commit_block.py`, `append_bitmap.py`), byte and output frames (`byte_frame.py`, `output_frame.py`), top-table selection (`top_counts.py`, `top_values.py`), snapshot save and restore (`snapshot.py`, `snapshot_values.py`), the trial scorer (`score_trial.py`) and the NEON and SSE footprint models. `zbm_fast_skip` proves the fast loop's skip marker. | The search loops of each strategy and their composition with the writers ([LZBITMAP encoder search](#lzbitmap-encoder-search)). Whole LZBITMAP encoder memory safety is therefore not proved. |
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
| `frama/lzfse_zopt_find_splits.py` (stub corrected) | The shipping `lzfse_zopt_find_splits` (182/182 obligations, 3/3 mutants rejected). Its `split_at` requires asked for `split_max_blocks` entries; the shipping code needs `split_max_blocks - 1`: `split_recurse` writes `out[*n_out]` only after `*n_out + 1 < max_blocks`, so at most `max_blocks - 1` entries, and `lzfse_zopt_scratch_init` carves `max(split_max_blocks - 1, 1)`. The stub now requires `max(split_max_blocks - 1, 1)` valid entries (the carve's count), the `split_recurse` stub and its CBMC contract ask for `max_blocks - 1`. Not an out-of-bounds bug: the stub was over-demanding. `split_recurse` itself has no proof (stub only). |
| `frama/lzfse_zopt_seed_greedy.py` | The shipping `zopt_seed_costs_greedy` (greedy pre-pass of the optimal parse), cut from `lzfse_encode_base.c` by the extraction gate: every candidate read stays inside the row `cand_count` bounds (with `cand_len & 0xffff <= 2359`, distance in [1, pos] taken as a requires), every histogram index (`l_occ0`, `m_occ0`, `d_occ0`, `lit_occ0`) is inside its table given the callee contracts (`l_base_from_value` < 20, `m_base_from_value` < 20, `lzfse_d_symbol` < 64), `pos` advances to at most `end_pos`, both `Lrem` loops and the main loop terminate, and the cost tables `zopt_refill_costs` is called with are valid. 156/156 obligations (121 goals, 35 smoke tests); 4/4 mutants rejected (literal, M, D and L symbol one table past the end). **Unproved assumptions:** `proof_copy_u32` stands for the three `memcpy` calls of the seed histograms (copies of uint32_t arrays; no enforcing proof, it is in `transformed` for the gate); `l_base_from_value`, `m_base_from_value`, `lzfse_d_symbol` are contracts only here (the `lzfse_l_symbol_ladder` CBMC target proves `l_base_from_value`'s <20/zero/nonzero contract; the M and D contracts have the existing `lzfse_m_symbol`/`lzfse_d_symbol` targets); `zopt_refill_costs` is a stub whose ensures (cost tables in [0, 6144]) has no proof and rests on libm `log2`; the candidate-content requires (`cand_len`, `cand_dist` ranges) are not ensured by `lzfse_zopt_build_candidates` (its `bt_insert_find` stub states nothing about contents), so the DP's candidate reads are conditional on them. |
| `frama/lzfse_zopt_backtrack.py` (**partial**, in-progress in the registry) | The shipping `zopt_backtrack` is four proved-or-partial pieces plus a shell (`CSRC_CHANGES.md`: round 2 moved the walk's three row scans into inline helpers; opcode-identical asm, `run_dp_range` unchanged at 1581 opcodes). **Proved and goal-locked (unchanged or new this round):** `zopt_bt_emit` 92/92 (its 2 mutants are rejected only by the dead-code smoke test they create, not by a memory goal); `zopt_bt_row` 10/10, `zopt_bt_best` 29/29, `zopt_bt_prev` 21/21, each with a mutant (`row_off_by_one`, `row_overrun` x2) rejected by a memory goal. **Round 3:** the shell is proved and goal-locked (180 obligations, 169 goals; its `ignore_walk_overflow` mutant only times out), and the gated script reports the walk at 567 of 569 split obligations (two timeouts, not locked). **`zopt_bt_walk` is NOT closed:** the last full run (30 s per goal, direct `frama-c`, not through the gated script) proved 197 of 203 obligations, counting the walk and its two ghost lemma functions `zopt_proof_row`, `zopt_proof_prev` (the lemmas pass). Open: the `assigns` parts for `rev_*` (exit and normal, part 4), an `assert zopt_rows_ok(...)` after the `rev_*` writes in the match branch (the two row-instantiation call requires after the write follow from it), the `zopt_bt_best` call requires that restates the row facts (two calls), and the `zopt_proof_prev` call requires. All are timeouts of CVC4/Z3 at 30 s, not refutations. No goal lock for the walk, no walk mutant run. What made progress: the nested `\\forall p \\forall t` row clauses are carried as the one named predicate `zopt_rows_ok` (a skolemized goal never matched its quantified twin hypothesis, even when textually identical, so the loop-entry and every `preserved` goal on those clauses timed out; as a predicate they close, and with it all loop invariants of the walk pass), helpers with tiny contracts for the three scans, ghost lemmas that instantiate the row facts, and `\\separated(dp_slot, rev_*)` (slot costs share WP's int32 memory with `rev_*`). Putting the instantiated row facts (`zopt_slots_ok`-style predicates) into the lemma ensures failed: the solvers do not unfold such a predicate in a goal. **New walk requires** (so the walk needs more than the forward ensures once stated per slot): every slot of every row has `cost < INT32_MAX`; the forward pass's cost bounds (`zopt_dp_forward`, itself partial) imply it, but nothing proves it yet, so it is an unenforced precondition. It is needed: with `cost0[p] == INT32_MAX` and slots that are all unreachable, the min search would return bucket 0 and the walk would read `dp_via_*[p]` of an unreachable position. **`zopt_backtrack`** shell (stubs for walk and emit): 85 of 86 obligations; the open one is the walk call's row-clause requires after `z->n_tuples = 0` (the write breaks the match that the predicate form gets for the others); the shell now states `\\separated(z, dp_cost0 / dp_via_len / dp_via_dist / dp_slot)`, which the real carve layout gives (arrays follow the struct in one allocation). Moving `z->n_tuples = 0` after the walk call did not fix it and grew `run_dp_range` by 8 opcodes, so it was reverted. **Not done:** the tiling ghost sum (`end_pos - pos == pending_lit + gS[nrev]`) and carrying it through emit; the `via_len <= 2359` bound (neither stated nor enforced); so `tally_tuple_subrange`'s `tiles` precondition and the `run_dp_range` shell (whose `zopt_backtrack` stub ensures `tiles`, which no proof gives) stay open. |
| `frama/lzfse_zopt_dp_forward.py` (**partial: 186 of 528 goals proved, 38 failed, 304 undecided when the run was stopped; a second run with narrower layout clauses reached 158 proved, 31 failed in 30 minutes**; no goal lock, in-progress in the registry) | The shipping `zopt_dp_forward` (forward DP: literal and match relaxations, repeat probe, candidate loop, slot rows) against the contract the backtrack script requires (rows well formed, costs in [-6144 (p - start), 20000 (p - start)] or unreachable, via fields tiled, every position reached). The proof run through `verify()` never got past its smoke tests (55 of about 300 in 18 minutes at 20 s per goal under this machine's load), so the numbers come from a direct `frama-c -wp` run without smoke tests, 20 s per goal, stopped after 40 minutes; nothing else is claimed. Failures so far: the `ensures` for the per-row invariant, `loop_invariant_10` to `16` (the match-relaxation window loops), the slot-row asserts and signed-overflow goals of the cost arithmetic (the per-step cost bounds are not discharged), so the no-overflow claim is open. No mutants (`--mutants` is accepted but does nothing). |
| CBMC `lzfse_copy_slot`, `lzfse_load2`, `lzfse_l_symbol_ladder`, `lzfse_match_extend_clamped` (+ `_dual64`, `_sse2`) | The callee contracts the DP's WP stubs state: `copy_slot` copies a slot (`*dst == *src`); `load2` reads two bytes (the proof-mode body, not the shipping `memcpy` form, as for the other loads); `l_base_from_value` returns < 20, 0 for 0 and >= 1 otherwise; `match_extend` with `length == 2` and `max_length >= 1` (the repeat probe calls it with `length > max_length` when one source byte remains) returns at most `max_length` and at least `length` when `max_length >= length`, on the portable, DUAL64 and SSE2 bodies. Each target is covered (all goals reached) and has a mutant it catches (`lzfse_copy_slot_drops_tail`, `lzfse_load2_reads_three`, `lzfse_l_symbol_ladder_shifted`, `lzfse_match_extend_clamped_no_clamp`). |
| `lzfse_encode_v1_header` | The shipping `lzfse_encode_v1_freq_table` and `lzfse_encode_v1_state`, built with NDEBUG, for any v1 header whose `literal_bits` and `lmd_bits` are in [-7, 0] (as `fse_out_finish` leaves them): both write only within `sizeof(lzfse_compressed_block_header_v2)` bytes, and the returned size is between the fixed fields and the whole header. The `lzfse_encode_v1_freq_table` and `lzfse_encode_v1_state` targets enforce the exact byte contracts `frama/lzfse_encode_matches.py` assumes, including the state writer's 32-byte frame, with the header beside the output or in its own object. 2/2 mutants (17-bit escape code, writes starting 100 bytes late). |
| `frama/lzfse_fast_emit.py` | The shipping `crushlzfse_fast_emit` in a model with the block arrays: fast-path writes stay inside `l_values`, `m_values`, `d_values` and `literals`, reads stay inside [anchor, mpos + 16), both paths keep the block invariant (`LZFSE_ENCODE_BLOCK_OK` at every index), and both meet the loop scripts' stub (214 goals; 4/4 mutants: literal room, match room, L bound removed, `src_literal`). No mutant with a verdict targets the M bound: removing it leaves only the invariant goal, which times out. `lzfse_backend_match` is its CBMC contract: it may refill the block and keeps the invariant. Beyond the stub it requires the invariant, `s->src` readable and separate from `s`, and `mpos - anchor` within uint32_t; the fast and lazy loop stubs carry `anchor == s->src_literal`, `1 <= rep <= 262139` and the uint32_t bound, and discharge them at the call. |

Open:

1. **Strategy loops.** `crushlzfse_encode_base_fast_impl` and
   `crushlzfse_encode_base_lazy_hw` require and ensure the invariant,
   `LZFSE_ENCODE_DST_IN_RANGE` and `LZFSE_ENCODE_KEEPS_AUX`; both WP
   scripts now state those clauses on the real state (see the table row),
   so the induction over the step contracts is checked by WP for the fast
   loop (the callee stubs are the open part, item 2). The lazy loop is checked the same way
   on the real state (table row).
   `lzfse_zopt_commit` is not covered (`lzfse_zopt_commit.py` is the DP
   workstream's and still assigns only `s->dst` and `s->src_literal` in a
   model without the block arrays). The WP proofs assume more than the
   CBMC strategy contracts used to require: the block fits the 16-bit
   tables (`src_end <= 65536`), `src_literal <= src_encode_i`, no optimal
   scratch, the output and stats words outside the state, and the strategy
   tables not overlapping the state's bytes. The CBMC contracts now
   require all of it (`LZFSE_ENCODE_STRATEGY_OK`, `LZFSE_ENCODE_APART`);
   `crushlzfse_encode_base_fast` and `_lazy` (CBMC) discharge it into the
   loop contracts, and the fast call site in `encode_block` discharges it
   (`--property` run on the instrumented goto, preconditions 6, 15 and 16
   of `crushlzfse_encode_base_fast`). The lazy call site's discharge is by
   inspection only: its property run was killed at 14 GiB, as the lazy
   call-site checks already were.
2. **Loop stubs.** Fast loop: `crushlzfse_fast_emit` meets its stub by
   construction (the loop imports the contract text from
   `frama/lzfse_fast_emit.py`, which proves it on the shipping body).
   `crushlzfse_fast_skip` enforces its contract in CBMC
   (`crushlzfse_fast_skip`, 3/3 mutants), `crushlzfse_fast_find` and
   `_index_match` in CBMC; the ACSL stubs restate those contracts and are
   matched by review, with the block invariant quantified where CBMC
   states it at the ghost index. Lazy loop: search, insert and score are
   unproved stubs (table row). `lzfse_backend_literals` and
   `lzfse_backend_match` are CBMC contracts restated in ACSL.
3. **`ts_sym`.** `lzfse_table_search` writes 3 x 10000 bytes through
   `zopt->ts_sym`. No CBMC contract states that buffer's validity:
   `LZFSE_ENCODE_AUX_OK` cannot, because the strategy contracts havoc
   `*zopt` and a validity clause on the havocked pointer fails as a
   pointer-primitive check even in assumed ensures. `frama/lzfse_encode_matches.py`
   requires it of `lzfse_encode_matches` and `lzfse_table_search`, and
   `frama/lzfse_table_search.py` proves the body writes only within it.
   Partly addressed: `LZFSE_ZOPT_LAYOUT_OK` (`lzfse_zopt.h`) now states
   that `ts_sym` follows `rev_lit_run` with 3 x `LZFSE_MATCHES_PER_BLOCK`
   bytes inside the scratch allocation when `table_search > 0` and is NULL
   otherwise, and the strategy-step contracts require the layout
   (CBMC `lzfse_encode_base` proves with it). Still open: nothing
   proves the carving establishes it (`lzfse_zopt_carve` does not
   complete, see the LZFSE row), and `lzfse_encode_matches` /
   `lzfse_table_search` CBMC contracts do not yet require the `ts_sym`
   region themselves (they belong to the strategy owner).
4. **Empty output.** `encode_checked` returns 0 for a NULL or empty
   `dst` before any strategy runs, and `encode_block` requires a non-NULL
   `dst` of nonzero size. The fast strategy's call-site checks in
   `crushlzfse_encode_block`, including the `LZFSE_ENCODE_DST_OK` requires
   that failed with `dst == NULL`, now pass (`--property` run on the
   instrumented goto, 297 s). One more case was open: an empty source may
   be NULL, and the raw-block fallback of `encode_block` is reachable in
   the proofs with `src == NULL`, `src_size == 0` (a strategy may fail with
   `DST_FULL` as far as its contract says), where `write_uncompressed_block`
   called `memcpy(p, NULL, 0)` and its contract required `src != NULL`, so
   the `encode_block` proof would have failed that requires. The body now
   skips the copy for `src_size == 0` and the contract accepts a NULL
   source then (a cold, once-per-block branch; `CSRC_CHANGES.md`); the
   `write_uncompressed_block` target covers a NULL empty source and a
   mutant restoring the unconditional `memcpy` is caught.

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
- **Strategy frames, and what they bought.** The fast and lazy strategy
  contracts used `object_whole` of the state and of every buffer. They now
  assign what the WP loop proofs assign (cursors and counts, the four block
  arrays, the output bytes, the stats words, the tables). With that,
  `crushlzfse_encode_base_fast` (41.5M variables, 91 s) and
  `crushlzfse_encode_base_lazy` (15.5M, 28 s) complete in a 20 and 16 GiB
  container; with the `object_whole` frames the fast target was killed in
  propositional reduction at 14, 18 and 20 GiB, on this tree and on the
  unmodified HEAD. A variant that also cut the three value arrays down to the
  cell at the ghost index (a form no WP proof enforces) passed too but was
  not kept, since the whole-array form already passes.
  `crushlzfse_encode_block` is still killed, at 16 GiB (cell form) and at
  20 GiB (whole-array frames, the shipped form), with 4,899 generated and
  2,903 remaining VCCs. It stays killed with every parameter and size fixed
  (fast level -3, a 4-byte source, a 200-byte destination, so no symbolic
  sizes and no LZVN fallback; cell-form frames, 16 GiB), and restricting
  `params.strategy` by assumption left the VCC counts unchanged. So neither
  the 160 KB state, symbolic sizes nor the number of strategies is the
  cause. Remaining differences from the passing strategy targets: the
  enforced wrapper with its per-store write-set checks, the
  `lzfse_encode_finish` and LZVN contract applications with
  `object_whole(scratch)` frames, and the symbolic-offset `memset` and
  `memcpy` models. Which is not isolated. A last try split the LZFSE
  attempt (scratch carve, strategy dispatch, finish) out of `encode_block`
  into its own function with its own contract and harness, so the
  fallbacks and the strategies were never in one goal; the attempt's target
  alone was also killed in propositional reduction at 20 GiB (after 133 s
  of SSA conversion). Reverted, with the csrc edit that it needed.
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

### LZBITMAP Frama-C scripts

State of every LZBITMAP encoder script in `frama/` on the current tree, run
with `WP_GATES_ALL=1` and the goal lock enforced. "Pass" means the run
completed, every goal was proved, no smoke test failed (no dead code or
vacuous assumption), the extraction and rewrite gates passed, and the goal
lock holds an entry. Anything else is "partial", with the goal count.

Rewrites of shipping functions are declared in each script as
`rewrite_check.Rewrite` and checked exactly by `wp_common`: the shipping body
is cut from `crates/*/csrc`, the declared edits are applied, and the result
must equal the generated body (see [frama/README.md](frama/README.md)). The
edits are annotations, calls to contracted helpers that assign nothing,
pure expressions replaced by contracts, `memcpy`/`memset` footprint models,
intrinsics renamed to portable-type contracts, constant bounds and regions
moved into their own functions. Every contract a rewrite relies on is an
assumption of that script, and is enforced by a CBMC target:
`zbm_encoder_bmprot`, `zbm_encoder_count_fold`, `zbm_encoder_row_geom`,
`zbm_encoder_key`, `zbm_encoder_number_table`, `zbm_encoder_table_defaults`,
`zbm_pack8_correct`, `zbm_row_*` (wave and `scan_lane` targets),
`zbm_fast_score`, `zbm_fast_hash8` and `zbm_fast_skip`. The Frama-C to CBMC
contract bridge for the four chunk builders is not done here (see
[LZBITMAP encoder search](#lzbitmap-encoder-search)).
`selector_budget.py`, `selector_steps.py`, `selector_preflight.py` and the
`proof_row_geometry` and similar functions in `literal_row.py` are lemma or
model functions (`harness_functions=`), not shipping text.

| Pass (goal-lock entries) | Scripts |
|---|---|
| Metadata writers | `period_metadata` 161, `bitmap_metadata` 190, `fused_metadata` 187, `trailing_table` 175, `build_metadata` 279, `metadata_bounds` 251 + 283 + 271, `metadata_selectors` 277 + 267 |
| Selector writer and lemmas | `selector_tight` 1433 (1479 goals, with its two witness builds), `selector_budget` 168, `selector_preflight` 73, `selector_steps` 99 |
| Literal path | `literal_writer` 154, `literal_recompute` 818, `literal_row` 6, `literal_totals` 66 |
| Counts and tables | `count_init` 34 + 33, `fold_values` 40, `table_category` 67, `tail_counts` 257, `top_counts` 185, `top_values` 173 + 18 |
| Blocks and frames | `commit_block` 105, `append_bitmap` 89, `byte_frame` 5, `output_frame` 14, `zbm_frame` 146 |
| Fast path | `fast_tail` 249, `fast_compose` 19 + 110, `fast_meta2` 56 + 232 + 232, `fast_builder` 201 + 1579 (`build_metadata_fast` 233 goals, `build_chunk_fast` 1606 goals, i.e. all of `zbm_build_compressed_chunk_fast` and `zbm_build_metadata_fast`) |
| Snapshots and trials | `snapshot` 58, `snapshot_values` 88 + 121 + 160, `score_trial` 119 |
| SIMD footprints | `zbm_neon_footprints` 121, `zbm_sse_footprints` 103 |

Not passing, and exactly why (state when this table was written; none of
these is claimed proved, and none has a goal-lock entry unless stated):

| Script | State |
|---|---|
| `selector_wide` | **Proved and goal-locked** (196 obligations, 168 goals). It proves a declared slice of `zbm_write_metadata_3` that omits the tight-capacity early return: under this script's precondition (`(bmp_cnt+1)/2` bytes of room) that branch is dead, which is why the full text failed the smoke gate, and `selector_tight` proves the path where it is live. In-progress only because the `vector_overrun` mutant is not conclusively rejected: its unproved goals only time out, even at 600 s. `selector_tight` has the same mutant gap on `main`. |
| `beam` | `beam_sort` (2030 goals), `beam_select` (837), `beam_trials` (3551) and `beam_decide` (1437) are **proved and goal-locked**; the `no_stack_guard` and `no_key_check` mutants are rejected; `beam_decide_no_empty_check` only times out at 300 s (the mutant loop now cuts it from the generated text, since it deletes the check the trial-block cut ends on). `beam_builder` (`zbm_build_compressed_chunk_beam`) is 2052 of 2053: the open goal is `call_zbm_emit_literals_requires_20_part6`, the literal prefix-sum relation `prefix[q+1] == prefix[q] + pc(bitmaps[q].bitmap)` on the path through `zbm_snapshot_restore`. `proof_literal_prefix` ensures exactly this, but on that path the bitmaps are read through a havoc of the snapshot restore, and Z3 runs out of memory and CVC4 times out at 600 s; an intermediate assertion (one bitmap, or the quantified relation) proves on the other five paths and not on this one. |
| `row_chunk` | **Proved and goal-locked** (3914 obligations, 3857 goals). In-progress only because the `row_chunk_no_short_first` mutant is not conclusively rejected (unproved goals only time out, even at 600 s). The row-loop and generic-block contracts it calls write `row_tab2` only when non-null; `row_loop.py` and `row_generic.py` (not passing) still state it unconditionally, so that restatement is not yet enforced by them. |
| `row_generic` | A run proved about 4970 of 6791 goals before it was stopped, with seven dead-code smoke failures (three in `zbm_score_and_commit_candidates`, four in `zbm_decide_block_row_generic`, at the `gate_on` initialisation and the `bytecnt == 8 && best_cost > accept * 8` test), so the vacuity gate fails whatever the goals do. Not diagnosed further: the contract appears to exclude a case the shipping code has. |
| `dp` | `proof_dp_row` is **proved and goal-locked** (5876 obligations, 5548 goals) after the round 2 split of the row into helper functions. `dp_decide` has no goal-lock entry and was not rerun to completion; `dp_builder` did not run. |
| `fast_loop` | The portable variant scheduled 12381 goals; 1378 were done (one failed: `proof_fast_loop_w1` `assert_rte_pointer_value_3`, CVC4 timeout and Z3 unknown error) when it was stopped. The neon and sse variants did not run. A complete run is about 2.5 hours per variant at two jobs. |
| `row_loop` | The extraction and rewrite gates pass for all 30 instances in both `avx2` variants (static check). No WP run completed; a first run reached about 2300 goals at 6 GiB before it was stopped. |

Result of the runs started last: `beam.py --only builder`
(`zbm_build_compressed_chunk_beam`, 1543 goals) had reached about 180 goals
with 12 failures, all of `ensures_4` (the destination and written-count
relation, many parts; CVC4 and Z3 time out), when it was stopped, so the beam
builder is not proved. Mutant runs (`--mutants`) completed for `byte_frame`
and `output_frame` only (every mutant rejected). `literal_row`'s
`wrong_row_start` mutant is not conclusively rejected: its unproved goals only
time out at 120 s, the gate's "mutant not rejected" case. The other scripts'
mutant runs were not re-run, and `metadata_bounds`, `row_generic` and the heavy
scripts have no or untested mutants.

Contracts that a passing script's rewrite relies on and no proof enforces
yet: `build_chunk_fast.py` calls `zbm_fast_loop` and `zbm_fast_tail_block`
through their contracts, and the `zbm_fast_loop` contract is the one
`fast_loop.py` has only partly proved (above). The builder contracts of
`fast_builder.py`, `row_chunk.py` and `score_trial.py` require a valid
`state->src` or `state->dest` pointer value and `dest`/`dest_end` in one
object; callers must establish that, and no script does.

### LZBITMAP encoder search

The search loops are not proved: the per-script table above gives what
ran and what did not. What each one needs:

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
- **Fast builder** (`zbm_build_compressed_chunk_fast`). `frama/fast_builder.py`
  now passes every gate for it and for `zbm_build_metadata_fast` (1602 and 233
  goals, locked), against the loop's contract. What is open is the loop's
  proof (`frama/fast_loop.py`, partial) and the bridge from that contract to
  the CBMC side.
- **Row block loop** (`zbm_build_compressed_chunk_row`). The per-block
  deciders run to about 550 lines with many inner loops, and
  `zbm_score_and_commit_candidates` and `zbm_read_needle` have no contracts.
- **DP** (`zbm_decide_chunk_dp`). Its later passes load `curr - p` for every
  recorded candidate without a check. That is safe only because the seeding
  pass records candidates in [8, block position], an invariant over the
  candidate table's cost-byte encoding that no contract states yet.
- **Beam** (`zbm_build_compressed_chunk_beam`). Reuses the DP candidate
  table and needs the same invariant.

### LZBITMAP builder contracts: what ties CBMC to Frama-C

The four chunk builders are replaced by contracts in the CBMC targets above and
have no CBMC proof of their bodies; the Frama-C scripts `row_chunk.py`,
`fast_builder.py`, `dp.py` and `beam.py` carry those proofs (their own gates
and goal locks are tracked on the proofs/lzbitmap branch, not here). The
chain between the two tools is:

1. **Contract text.** `frama/zbm_builder_bridge.py` takes each proving script's
   generated program, cuts the builder body to a declaration (the ACSL
   contract text is then the prover's own) and proves, for a wrapper carrying
   the CBMC contract translated from `libzbitmap.c` by `cbmc_acsl.py`, that
   the ACSL contract implies the CBMC one: `row` 187/187, `fast` 159/159, `dp`
   208/208, `beam` 220/220 obligations (goal-locked; 4 mutants, one per builder,
   are rejected: see the last item below).
2. **What the bridge adds, and trusts.** Separation of the proof cells
   (`proof_hdr_cell`, `proof_stage_cell`, `zbm_pack_row`'s cell) from the state
   and the buffers; typed ranges for the carve (DP and beam) in place of CBMC's
   byte layout, with CBMC's byte-layout conjuncts dropped; and the union
   overlay `p.row == p.dp.row / p.beam.row` that the shipping code relies on
   (libzbitmap.c `zbm_state_begin`'s caller) and the Frama-C builders read.
   `zbm_carve_layout` (CBMC, 3 mutants) checks all of these on the shipping
   `zbm_state_begin` for every accepted params value: typed ranges inside the
   carve, aligned, pairwise disjoint, in one allocation; the overlay values and
   `ZBM_ROW_PARAMS_OK(p.row)`. Until that target and the bridge are both
   replayed, the extras are assumptions.
3. **Frame.** The builders' CBMC frame is `__CPROVER_object_whole(state)` plus
   ensures that the fields the builders do not touch keep their values
   (`ZBM_BUILDER_KEPT`). Byte-slice frames over the state made CBMC's havoc of
   the replaced call unsolvable (OOM at 15 GiB, row alone). `CSRC_CHANGES.md`
   lists the annotation edits.
4. **Callees the Frama-C builders model.** The builder proofs call
   `zbm_row_prepare_index`, `zbm_row_index_range` and `zbm_fast_prepare_index`
   as bodiless models "contract checked by CBMC". `frama/zbm_cbmc_models.py`
   proves the CBMC contracts imply those models: `row_prepare_index` 31,
   `row_index_range` 13, `row_index_range_generic` 13 and `fast_prepare_index`
   18 locked goals, with its four mutants rejected. Other such stubs (`zbm_encoder_bmprot`,
   `zbm_encoder_row_geom`, the `zbm_row_*` wave and `zbm_fast_*` helpers,
   popcount, intrinsics) are matched by comment and review only.

Open gaps in this chain, besides those above:

- The CBMC mutant `zbm_single_chunk_no_tie_fallback` (disable the rule that
  a compressed chunk tying the raw size is stored raw) survives, so it is
  removed from run.sh: `proof_memcpy` has no value model, so no harness
  assertion can tell a raw copy from a havoc'd compressed chunk. The rule is
  checked by neither tool.
- The loop targets' mutant for `zbm_compress_generic`'s own too-small-scratch check survives (the harness supplies exactly-sized scratch) and is not in `run.sh`; that check is covered by no target. The loop mutants `zbm_loop_no_dest_advance` and `zbm_loop_no_src_advance` are caught.
- The `zbm_compress_single_chunk_*` allowlists (`coverage/allowlist`)
  are harness-setup branches (NULL params, calloc arm, the three builders the
  strategy excludes), each with its reason.
- The bridge mutants (4) are contradictory preconditions rejected by WP's
  smoke tests; WP times out, rather than refutes, an implication that does
  not hold, so they test the vacuity gate, not the tightness of the contract.

Not closed: the search loops and builder bodies are proved only as far as the
Frama-C scripts go; `crushlzbitmap_encode_buffer` does not finish (killed at
12 and 15 GiB), `zbm_compress_loop_dp` and `_beam` were not run.

How the dp and beam single-chunk targets became solvable: they were killed at
12, 14, 15 and 40 GiB while a harness assumption fixed `max_candidates` and
`beam_width` to 1 (that reduction made CBMC run away within seconds; it is
removed). Without it, `zbm_compress_single_chunk_dp` needs 21 GiB and 34
minutes (main, reachability and coverage), `_beam` 22 GiB and 22 minutes for
main and reachability, nearly all of it in the SAT solver. Replacing the carve
predicates by separately checked layout facts was not needed.

LZBITMAP encoder helpers with exact-value proofs: `zbm_diff_bitmap_correct`,
`zbm_pack8_correct`, `zbm_encoder_nibbles_correct`,
`zbm_encoder_vector_nibbles_correct`, `zbm_encoder_key` and the
`*_values` targets. These compare the shipping code with an independent
model for every input in a finite domain.

The LZBITMAP encoder search loops and the Rust encoder entry points have
been source reviewed and are fuzzed. Review and fuzzing do not close the proof
obligations above.
