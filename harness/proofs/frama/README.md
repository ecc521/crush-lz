# Frama-C WP proofs

Each Python script here is one Frama-C WP target. It extracts the shipping
function from the codec source, adds ACSL annotations, runs WP, and checks
the result with `wp_common.py`: a clean exit, no unexpected warnings, the
locked goal set, and every goal proved. `--mutants` also runs the script's
unsafe source variants, each of which must leave a goal unproved by
something other than a timeout. [Proof gates](#proof-gates) lists every
check `verify()` applies. [../COVERAGE.md](../COVERAGE.md) lists what each script proves.

`registry.py` lists every Python file here as a proof, an in-progress
proof, a library module or a gate. `replay.py` runs proofs and in-progress
scripts, and reports the latter as `in-progress`, never as passes. An
unlisted file is an error.

Build the image from this directory's Dockerfile and run from the repository
root. Its default entry point is `period_metadata.py`; pass
`--entrypoint python3` and a script path to run any other:

```sh
docker build -t crushlz-frama-period:bookworm harness/proofs/frama
docker run --rm -v "$PWD:/work" -w /work --entrypoint python3 \
  crushlz-frama-period:bookworm harness/proofs/frama/lzvn_decode_native.py --mutants
```

The image uses Debian bookworm's Frama-C 25.0-beta (Manganese), Why3 1.5, CVC4
1.8 and Z3 4.8.12. Logs and generated sources go to
`harness/build/proofs-frama-*`.

## Proof gates

`wp_common.verify()` applies these to every call. A gate failure raises
with the list of failures, and the evidence JSON records them under
`gate_failures`. For expected-success runs the two gates that need no solver
(extraction, undefined functions) run first, and a failure there stops before
WP; `WP_GATES_ALL=1` runs WP anyway so every gate is reported.

| Gate | Applies to | Fails when |
|---|---|---|
| Vacuity | proofs | any `-wp-smoke-tests` result is not `[Passed]`: WP proved a requires clause inconsistent or a statement or call unreachable |
| Goal lock | proofs | a goal in `goals.lock.json` is missing, a goal is not in the lock (unless `WP_UPDATE_GOALS=1`), or the call has no lock entry |
| Undefined functions | proofs | a function reachable from the `-wp-fct` list has neither a body nor an ACSL contract |
| Extraction | proofs | a `-wp-fct` function is neither shipping code nor declared by the script |
| Axioms | proofs | the program declares an ACSL `axiom` not listed for its script in `axioms.json` (axioms are assumed; prefer a proved lemma) |
| Lemmas | proofs | the program declares an ACSL `lemma` and a separate `-wp-prop @lemma` run does not prove every lemma (`-wp-fct` never schedules lemmas) |
| Ghost generalization | proofs naming `lzvn_proof_front_pos`/`_slot`; `ghost_generalization.py` (family, `--self-test`) | C or ghost code names a ghost; the ghosts are not bare `logic integer` declarations; an axiom, lemma, admit or assumes names one, or a clause constrains one without naming program state; a function whose requires names a ghost has a caller outside `FAMILY_PROVED`, or a stub of it drops that requires; a generalization function is proved by WP, or its contract is not `requires I(g); assigns \nothing; ensures \forall a, b; I(a, b)` with only the Here label. The soundness argument is in the script |
| Mutant rejection | mutants | no smoke test fails, and every prover verdict on every unproved goal is Timeout, Stepout or Failed |

Every run passes `-warn-invalid-pointer` and `-wp-smoke-tests`. The parsed
goal and smoke-test names must add up to WP's `Proved goals` total, so a
change in log format fails instead of passing silently.

**Goal lock.** `goals.lock.json` maps `script [flags]::verify-name` to the
sorted goal names of that expected-success run. Flags that change the
program (`--arm`, `--only X`) are part of the key; `--mutants`, `--output`,
`--timeout` and the print/audit flags are not. `WP_UPDATE_GOALS=1` writes the
entry after a run that passes every other gate, accepting new goals; it never
accepts a missing goal, which needs the entry deleted by hand and a reviewed
commit. The `minimum` argument is still accepted but no longer checked.

**Undefined functions.** Frama-C `-metrics -metrics-cover` lists the
functions reachable from the WP targets (Frama-C libc excluded). Each one
without a body is recorded in `undefined_functions` with `contract` true or
false; WP assumes such contracts without proof, so `inventory.py` must map
each to a proof that enforces it. Defined functions that are reachable but
not WP targets are recorded in `unverified_callees`, since WP assumes their
contracts too.

**Extraction.** For each `-wp-fct` function the brace body is taken from the
generated file, comments (including ACSL) are removed and whitespace is
collapsed. It is `shipping` when that text is a substring of a likewise
normalized file under `crates/*/csrc`, and `included` when it is defined in a
csrc file the generated program `#include`s. Otherwise the script must
declare it:

- `harness_functions=[...]`: proof wrappers, bridges and lemma functions
  (normally named `proof_*` or `bridge_*`).
- `transformed={name: 'reason, and the script check that validates the
  transform'}`: shipping code rewritten for WP, such as the computed-goto
  dispatch in `lzvn_decode_native.py`. A string value is only a note: the
  script has to validate the rewrite itself.
- `transformed={name: rewrite_check.Rewrite(...)}`: shipping code that the
  script edits, with the edits declared and **checked here**. The gate cuts
  the shipping body out of `crates/*/csrc` (optionally a piece of it), applies
  the listed edits to its normalized text and requires the result to equal
  the generated body exactly, so an edit the script does not declare, or one
  that stopped matching after the shipping text changed, fails the gate. The
  evidence records each function's source, piece and edits. Edit kinds:
  literal `(old, new)` pairs, regexes (`(pattern, repl, 're')`), `cut`
  (a region moved into its own function and replaced by the call), `pre`
  (a callable for preprocessor branch selection), `select` (the body from a
  per-branch definition) and `macro` (a function defined by a shipping macro,
  checked as the macro text plus its invocation). Scripts that build their text
  with a chain of replacements record those replacements (`sub()` in
  `beam.py`, `dp.py`, `row_chunk.py`, `row_generic.py`, `row_loop.py`) so
  the declared edits are the ones the script performs. Comments, and so ACSL
  annotations and ghost code, are invisible to the comparison.

What an edit may be, and why it is not a different program: an annotation
(a comment); a local read only by annotations (a prefix-sum array filled by
a helper that assigns only that array); a call to a contracted helper that
assigns nothing (an arithmetic fact, a lemma); a pure expression replaced by
a contracted function whose contract is checked elsewhere (the CBMC
`zbm_encoder_*` and `zbm_row_*` targets); a library call (`memcpy`,
`memset`) replaced by a footprint model; an intrinsic renamed to its
portable-type contract; a constant bound (`W`, `ways`, `la`, `rec`) as the
always-inline wrapper compiles; and a region moved into its own function
called by contract. The contracts a rewrite relies on are assumptions of
that proof; each enforcing proof is named in the edit's `reason`, and a
contract with no enforcing proof is listed in COVERAGE.md.

The classification is recorded in `extraction`. Mutants skip this gate.

**Mutants.** A mutant counts as rejected only if some unproved goal received
a verdict other than Timeout, Stepout or Failed from at least one prover
(Z3 4.8 reports Failed on valid goals too). Mutant runs use a fixed
`-wp-par` (`WP_MUTANT_PAR`, default `MUTANT_PAR`) and a timeout of at least
`MUTANT_TIMEOUT` seconds and the largest timeout of any expected-success call
in the same process, so a prover's Unknown is not cut to Timeout under load.
`WP_MUTANT_TIMEOUT` raises it and is ignored below that floor (the evidence
records `mutant_timeout_note`). `-wp-steps` is not used: Z3 4.8 reports an
exhausted step limit as Unknown, which this rule would count as a rejection. Mutant runs also drop the
provers' own time options (`PROVER_TIME_OPTS`) through a generated Why3 config,
since CVC4 and Z3 answer their own wall-clock limit with unknown; only
why3cpulimit stops a prover, and that is a Timeout. So an Unknown is a prover
giving up on its own, such as CVC4's `incomplete`. Smoke tests run on mutants and are
recorded, not gated. `no_prover_timeout_unproved` lists the stricter set
where no prover timed out.

## Metadata writers

Three LZBITMAP encoder scripts prove the shipping metadata writers. They
cover arbitrary period-byte counts in `[0, 2]`,
every block count in `[0, 4096]`, and arbitrary selector-table bytes.

| Script | Coverage | WP obligations |
|---|---|---|
| `period_metadata.py` | Period metadata, including bulk stores and the exact-capacity fallback | 148 |
| `bitmap_metadata.py` | Bitmap metadata, including its real selector builder and exact-capacity fallback | 171 |
| `fused_metadata.py` | Fused period/bitmap stores, exact scalar period summation, overlapping relocation and header writes | 162 |

Every obligation must pass. The totals include shared bookkeeping and trial
initialization helpers; they are not counts of distinct functions. Each writer
keeps successful cursors in their original allocation and within capacity.
Failure or refusal leaves the destination cursor and written count unchanged.
The annotated loops terminate. With written-count headroom for the maximum
component extent (two, one or three bytes per block), the written-count
increment equals the destination advance. Every result also retains one
allocation and an ordered destination/end cursor pair. This does not establish byte correctness or
whole-encoder safety.

```sh
docker run --rm -v "$PWD:/work" crushlz-frama-period:bookworm --mutants
docker run --rm -v "$PWD:/work" --entrypoint python3 crushlz-frama-period:bookworm \
  harness/proofs/frama/bitmap_metadata.py --mutants
docker run --rm -v "$PWD:/work" --entrypoint python3 crushlz-frama-period:bookworm \
  harness/proofs/frama/fused_metadata.py --mutants
```

Logs and generated sources go to
`harness/build/proofs-frama-{period,bitmap,fused}`.

The bitmap and fused targets use consequences of the registered CBMC
`zbm_encoder_key` proof: the key's exact arithmetic form, its high/low bytes
and its bound for period counts at most two. Its harness explicitly checks
these consequences. Replay that prerequisite whenever the source changes:

```sh
docker run --rm -v "$PWD:/work" crushlz-proofs:6.11.0 \
  sh harness/proofs/run.sh zbm_encoder_key
```

The targets retain source slices containing the actual writer bodies, with
loop annotations and verified read-only prefix bookkeeping. For the fused
writer, the actual scalar summation body also receives the bookkeeping array
as an extra read-only proof parameter. Its computed total is proved equal to
the final prefix. No prefix-sum axioms or alternate writer algorithms are
assumed. Unrelated functions in the slices are not WP targets.

WP uses the default Typed memory model without unsafe cast options. Pointer
validity within the state allocation alone may permit a read into a neighboring
member, so the bitmap and fused targets additionally assert the actual table
and selector-array index expressions' member-array bounds.

The external footprint models are standard `memcpy` specialized to the
writer's two-byte copy from a local word, and standard `memmove` for the fused
writer's overlapping byte span. All required source/destination validity and
`memcpy` separation conditions are proved at calls. The models permit writes
only to destination bytes and do not promise byte values. The library,
compiler and proof toolchains remain trusted. As in the CBMC suite, native
SIMD helper semantics remain a review assumption: WP selects the portable
scalar period total; the existing CBMC target checks native vector read
footprints. Native SIMD arithmetic is not separately solver-proved here.

The state must be valid. The output span must be disjoint from the whole
state or contained within its metadata scratch array. It must also be disjoint
from the cursor/count fields and the bitmap, period, selector and selector-table arrays
these writers access. Output may occupy `state->meta_scratch`, as trial scoring
does. Each target also proves that the exact three shipping trial-initialization
statements establish output independence, cursor validity and the 16 KiB
capacity. The fused header must be valid and disjoint from state/output.
Both destination cursors belong to one live allocation; a zero-capacity cursor
may be one past its end. Capacity is at most `2^48`; the platform is LP64 with
eight-bit bytes and little-endian keys.

There are 13 deliberately unsafe WP variants: three period, five bitmap and
five fused. Each must leave unresolved proof obligations. They check inadequate
capacity, extra writes or advances, selector-array/table bounds, and an oversized
relocation source. These are negative deductive-proof checks, not reported SMT
counterexamples. Eight period and nine bitmap executions of the unmodified
full source additionally witness boundary contracts under ASan/UBSan. Fourteen
fused cases exercise external and internal scratch destinations, in both
portable and native builds. These finite executions do not replace proofs.

Sharper safe bulk conditions are also proved: `2 * bmp_cnt <= room` for periods
(147 obligations), and `bmp_cnt <= room` for bitmaps (170 obligations). The last
speculative store begins no later than `2 * (bmp_cnt - 1)` or `bmp_cnt - 1`,
respectively.

The selector, literal and trailing-table writers and the metadata caller
that composes them have their own scripts here. The LZBITMAP strategy
builders are not proved to establish these writers' preconditions; see
[../COVERAGE.md](../COVERAGE.md).

## Cache

Passing runs are cached in `harness/build/wp-cache`, keyed by the generated
program, the command, the Frama-C version, `wp_common.py` and the goal lock
entry. A rerun only solves scripts whose input changed. `WP_CACHE=off`
disables it.
