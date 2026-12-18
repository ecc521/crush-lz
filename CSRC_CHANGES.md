# Non-annotation edits to `crates/*/csrc` (branch `proofs/lzfse-dp`)

Asm check: `clang -O3 -S` for arm64 with the `harness/flags.mk` flags
(`-O3 -std=gnu99 -fno-strict-aliasing -DNDEBUG`) on `lzfse_encode_base.c`,
original (`HEAD`) against the working tree; opcode-sequence diff per function.

## `lzfse_encode_base.c`: `run_dp_range` split into helpers (hot, needs a benchmark)

`run_dp_range` is the optimal parse's per-range DP (the level that uses the
zopt strategy). Its body is now four functions, so each can be proved against a
contract and cut from the shipping text by the Frama-C extraction gate:

- `zopt_seed_costs_greedy` (greedy pre-pass that seeds the cost tables),
- `zopt_dp_forward` (the forward DP over positions, candidates and repeat probe),
- `zopt_backtrack` (backtrack and tuple emission, returns `tuple_overflow`),
- `run_dp_range` (shell: sets `bucket0`, `maxb`, `max_live`, `tuple_tax`, calls the three).

The three helpers are `LZFSE_INLINE` (always_inline), and the statements are
the original ones moved verbatim; locals the pieces share (`bucket0`, `maxb`,
`max_live`, `tuple_tax`, `cstride`, ...) became parameters.

`zopt_backtrack` is itself split once more, so its two halves are proved in
contexts that hold only the arrays each touches: `zopt_bt_walk` (backtrack over
the DP rows, records edges in `rev_*`, returns a small struct `zopt_walk` with
`nrev` or -1 on overflow and the leftover literal run) and `zopt_bt_emit`
(replays `rev_*` into `tup_*`); `zopt_backtrack` calls the two. All three are
`LZFSE_INLINE`; the statements are the original ones.

Asm result (`clang -O3 -S`, arm64, `harness/flags.mk` flags): after the first
split only `_run_dp_range` differed from the original, 1582 to 1594
instructions. After the second split `_run_dp_range` is 1582 instructions again,
the same count as the original, with 18 opcode-sequence hunks (a `cmp`/`csel`
reorder in two places, prologue and stack-slot moves, and the backtrack's
reload order); no other function differs. Not asm-identical, so please
benchmark zopt levels 6 to 11 anyway.

## `lzfse_encode_base.c`: `zopt_bt_walk` row scans moved into three helpers (round 2, once per backtrack step, asm-identical)

`zopt_bt_walk` read each DP row through three inline scans (the cheapest-state
search at `end_pos`, the same search after a match edge, and the predecessor
search on a literal step). Round 2 moves them into `LZFSE_INLINE` helpers so
each loop is proved in a context that holds only the row: `zopt_bt_row`
(`slot + (size_t)pos * (size_t)nslots`), `zopt_bt_best` (min search, returns the
bucket) and `zopt_bt_prev` (predecessor bucket). The statements are the original
ones; the dead `final_best` local is gone (it was never read after the scan).
Not in a per-byte loop: one call per walked edge or literal.

Asm result (`clang -O3 -S`, arm64, `harness/flags.mk` flags, `lzfse_encode_base.c`,
HEAD against the working tree): the opcode sequence of every function is
identical, `_run_dp_range` is 1581 opcodes before and after (the same count as
the 1582 round 1 recorded under its counting). The raw assembly text differs
(register and stack-slot choices); no hot-loop function changed its opcodes.
An attempt to move `z->n_tuples = 0` after the walk call (to make a proof
obligation easier) grew `_run_dp_range` to 1589 and was reverted.

## `lzfse_encode_base.c`: dead `sublen_window == 1` branches removed (hot, asm-neutral)

`ZOPT_SUBLEN_WINDOW` is 2 or 4, so the `== 1` special cases in `zopt_dp_forward`
were unreachable; the WP smoke test (dead code is a failure) rejects them. They
are now inside `#if ZOPT_SUBLEN_WINDOW == 1 ... #endif` before the generic
loops. Asm effect: the `cmp`/`csel` reorder counted above, same instruction count.

## Annotation-only (not counted above)

- `lzfse_zopt.h`: `ZOPT_PROOF_FOLLOWS`, `LZFSE_ZOPT_FOOTPRINT`,
  `LZFSE_ZOPT_LAYOUT_OK`, `LZFSE_ZOPT_KEEPS_LAYOUT`, all under `LZFSE_PROOF`.
- `lzfse_encode_base.c`: the `split_recurse` CBMC requires now asks for
  `max_blocks - 1` writable entries (it asked for `max_blocks`): the function
  writes `out[*n_out]` only when `*n_out + 1 < max_blocks`, and the carve
  allocates `max(split_max_blocks - 1, 1)`.
- `lzfse_encode_base.c`: `LZFSE_REQUIRES`/`LZFSE_ENSURES` on `run_dp_range`,
  `lzfse_zopt_build_candidates`, `lzfse_zopt_find_splits`, `lzfse_zopt_commit`,
  all in the `LZFSE_BASE_PROOF` declarations (compiled out of the shipping build).

## Output check

A driver (`harness/build/diff/drv2.c`, not committed) encodes 7 files (words,
clang, ls, services, two csrc files, Cargo.lock; first 192 KiB each, in 64 KiB
chunks) at levels 0 to 11 with the `HEAD` csrc and the working-tree csrc and
hashes every chunk's output: 176 non-empty chunks, hashes identical. The
levels 6 to 11 (zopt) run `run_dp_range`.

Retraction: an earlier version of this note said the encoder output depends
on the destination's previous contents. That was a bug in my driver (it hashed
`r = sum of chunk sizes` bytes of a buffer that holds only the last chunk).
Re-checked with a sweep (`harness/build/diff/sweep.c`, not committed): both
codecs (LZFSE `crushlzfse_encode_buffer`, LZVN `crushlzvn_encode_buffer`),
levels -5 to 11 (including 0), 5 input kinds (random, zeros, periodic, mixed,
patterned) at 29 sizes from 0 to 65536, `dst` and scratch pre-filled with 0x00,
0xFF and 0xA5 in three runs: 4930 encodes, every byte inside the returned
length identical across fills, identical sizes, every stream decodes back to
the input. No unwritten bytes inside the returned length. The encoder does
write a few bytes just past the returned length (a wide store at offset `r`,
e.g. n=15 gives r=27, db=31, byte 27 touched); that is inside the
`crushlzfse_encode_bound` buffer, and no write reached the bound in any run.
No csrc change needed.

# Non-annotation edits to `crates/*/csrc` (branch `proofs/lzvn`)

All edits are in `crates/crushlzfse/csrc/lzvn_encode_base.c`, in code that
runs once per block or once per output tuple. No DP recurrence, candidate
search, match loop or copy loop is touched. Encoder output is byte-identical
to the base commit on 2,300 encodes (levels 1-10, 64 KiB blocks and 3/5
cuts of them, repo sources, binaries, a dictionary, Fibonacci/period/random
synthetic inputs; FNV hash of every returned size and byte equal, and no
encode returned 0).

| Function | Hot/cold | Change | Why | asm / speed |
|---|---|---|---|---|
| `lzvn_pareto_total_cost` | cold, once per block | returns `-1` instead of a garbage minimum when `count[end_pos]` is outside `[0, k_cap]`, or the minimum is outside `[0, 1,000,000]` (an empty row yields INT32_MAX). A real cost is at most 8 bytes a position, 524,288 at most. | the CBMC contract `ensures -1 <= result <= 1000000` is now enforced by the body on its own instead of relying on the DP having filled the row validly | not in any loop; entry point checks `expected < 0` |
| `lzvn_zopt_commit` | cold, a few compares per output tuple | new parameter `end_pos`; rejects (returns 0) a tuple that runs past `end_pos`, a `D` outside `[1, 65535]`, an `M` of 1 or 2 that `emit()` cannot encode (M == 2 only as a repeat of the previous distance with no 1-3 literal tail, which is what the DP produces), and `n_tuples > max_tuples` | the contract no longer depends on unproved DP output invariants: the tuple reads and `emit()`'s own requires are checked here | per-tuple, beside an `emit()` of tens of instructions. Valid DP output never trips it (see hash equality above) |
| `lzvn_pareto_backtrack` (new, `noinline`) | cold, once per block | the pick-best-state, backtrack and tuple-reverse tail of the four DP bodies (k2/k4/k6/generic) moved into one function, with range checks on every link it follows (`via_len`, `src_slot`, `run_start_pos`, `run_start_slot`) and `count[end_pos] in [1, k_cap]` | memory safety of the backtrack no longer depends on a front invariant the forward pass would have to prove; one proved copy instead of four macro copies | the four inlined copies in `lzvn_encode_optimal_buffer_pareto` shrink (5,369 -> 5,056 arm64 instructions in that function). Levels 8-10 use k2/k4/k6, whose DP loops are not edited. The generic body (k not in 2/4/6, used by no shipped level) now calls `lzvn_literal_prefix_cost` out of line. Timings (levels 8/9/10, 64 KiB blocks, interleaved, noisy shared machine): base 9.2-9.7 / 6.1-6.7 / 4.8-5.2 MB/s, new 9.2-10.1 / 6.0-6.7 / 4.7-5.1 MB/s: no difference beyond noise |
| `lzvn_encode_optimal_buffer_pareto` | cold, once per call | validates `n_tuples`, uses the `-1` of `total_cost`, bounds the last literal run before `lzvn_literal_final_cost`, passes `end_pos` to commit | same as above | n/a |

`crushlzvn_candidate_test.c`, `crushlzvn_max_tuples_test.c` and
`crushlzvn_pareto_dp_test.c` pass the new `end_pos` argument to
`lzvn_zopt_commit`.

Annotation-only edits (the `LZVN_REQUIRES`/`LZVN_ENSURES` macros expand to
nothing outside a proof build): the CBMC contracts of
`lzvn_zopt_build_candidates` (explicit array ranges and disjointness instead
of the layout macros, so they translate to ACSL), `lzvn_pareto_run_dp`
(requires `start_pos == 0` and `end_pos + 8 <= src_end`; the two `n_tuples`
and last-run ensures are dropped because the entry point now checks them
itself) and the two above. `lzvn_pareto_backtrack` copies `z->max_tuples` and
the six `z` array pointers into locals first, so its loops do not depend on
int32 stores leaving the header alone; the range checks use signed compares.
Regression test: `harness/conformance/crushlzvn_commit_validation_test.c`.

# csrc changes: proofs/lzfse-strat

One executable edit (cold, below); every other edit is inside a proof-only
contract (`LZFSE_REQUIRES`, `LZFSE_ASSIGNS`, or a `#define` used only by one),
and those macros expand to nothing outside a proof build.

| File | Change | Hot or cold | asm diff |
|---|---|---|---|
| `lzfse_internal.h` | New proof-only macros `LZFSE_ENCODE_APART` and `LZFSE_ENCODE_STRATEGY_OK`. Added as `LZFSE_REQUIRES` to the contracts of `crushlzfse_encode_base_fast` and `crushlzfse_encode_base_lazy`: the block fits the 16-bit tables (`src_end <= LZFSE_ZOPT_BLOCK_SIZE`), `src_literal <= src_encode_i <= src_end`, `zopt == NULL`, `DST_IN_RANGE`, the output and stats words are not the state object, and the strategy tables do not overlap the state's bytes. | annotation only | `clang -O3 -S` of `lzfse_encode_base.c` and `crushlzfse.c`: identical before and after |
| `lzfse_encode_base.c` | The same added `LZFSE_REQUIRES` lines on `crushlzfse_encode_base_fast_impl` and `crushlzfse_encode_base_lazy_hw`. | annotation only | identical |
| `lzfse_internal.h`, `lzfse_encode_base.c` | New `LZFSE_ENCODE_STRATEGY_FRAME`: the write frame of `crushlzfse_encode_base_fast(_impl)` and `_lazy(_hw)` is now the cursors and counts, the four block arrays, the output bytes, the stats words and the tables (what the WP loop proofs assign) instead of `object_whole` of the state and of every buffer. | annotation only | identical |
| `crushlzfse.c` `write_uncompressed_block` | `if (src_size > 0) memcpy(p, src, src_size);` (was an unconditional `memcpy`), and the contract accepts a NULL source when `src_size == 0`. An empty input may carry a NULL source; `memcpy(p, NULL, 0)` is undefined in C17, and the `encode_block` proof can reach the raw block with it. | cold: once per block, only on the raw fallback | `clang -O3 -S` of `crushlzfse.c` differs from HEAD by one added `src_size == 0` test before the raw copy and the resulting instruction shuffle (with `-g0`, comments, labels and register numbers normalised, 93 diff lines remain, all inside `encode_checked`, where `encode_block` is inlined: spill-slot and register reshuffling around the raw copy, plus one added compare-and-branch; the per-strategy loops are in `lzfse_encode_base.c`, whose assembly is identical, and no other function in `crushlzfse.c` differs); `lzfse_encode_base.c` assembly is identical. Not timed: the branch is once per raw block, never in a per-byte loop |

Output is byte-identical: the guard only skips a zero-length copy.

# csrc changes on proofs/lzbitmap-cbmc

All edits are in `crates/lzbitmap/csrc/libzbitmap.c`, inside `ZBM_REQUIRES`,
`ZBM_ENSURES`, `ZBM_ASSIGNS` and `ZBM_LOOP_INVARIANT` annotations and the
macros that expand to them. `ZBM_*` is empty unless `ZBM_PROOF` is defined
(`#define ZBM_REQUIRES(...)` and the others), so no shipping token changes.
Hot/cold: none of it is code, so there is no hot-path change. Checked:
`clang -O3 -c` (arm64, `-I crates/lzbitmap/csrc`) on `libzbitmap.c` before
and after gives disassembly of the same 29766 lines, differing in one
immediate, a `__LINE__` constant (`mov w2, #0x19bb` vs `#0x19cb`) that moves
with the added annotation lines.

| Edit | Where | Why |
| --- | --- | --- |
| `ZBM_SLICE`, `ZBM_BUILDER_SCRATCH` removed | before the builders | Byte-slice frames over the 1.4 MiB state made CBMC's havoc of a replaced builder call unsolvable (OOM at 15 GiB). |
| `ZBM_SAME`, `ZBM_CHUNK_KEPT`, `ZBM_BUILDER_KEPT`, `ZBM_LOOP_SAME`, `ZBM_LOOP_KEPT` added | before the builders | The kept fields as ensures / loop invariant: every state field the builders leave alone (`params`, buffers, `preread`, `prewritten`, carve pointers, ...). |
| builder, `zbm_compress_single_chunk`, `zbm_compress_generic` loop `assigns` | the four builders, single_chunk, the loop | frame = `__CPROVER_object_whole(state)` (a superset of the old frame) plus the kept-field ensures, so "everything not listed is unchanged" still holds. |
| `ZBM_BUILDER_ENSURES` | macro | adds `ZBM_BUILDER_KEPT`; `src == old(src) + read` is stated as `same_object` and an offset difference, so the check does not form an out-of-bounds pointer. |
| `ZBM_ENSURES(ZBM_CHUNK_KEPT(state))` | `zbm_compress_single_chunk` | the caller keeps the fields. |
| `ZBM_LOOP_INVARIANT(prewritten == ZBM_MAGIC_SZ \|\| prewritten >= ZBM_MAGIC_SZ + sizeof(struct zbm_chunk_hdr))` | `zbm_compress_generic` loop | The loop contract had no lower bound on `prewritten`, so `*out_len >= 4 + sizeof(hdr)` (magic plus terminator chunk) could not be derived after the loop; found by `zbm_compress_loop_row` (the harness assertion failed on the old contract). |

The asm check above was run before the last row (one more annotation line, same macro): the object code is unchanged by construction, since `ZBM_LOOP_INVARIANT` expands to nothing without `ZBM_PROOF`.
