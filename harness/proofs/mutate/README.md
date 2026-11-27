# Generated guard mutants

Every guard in code under proof gets a mutant that removes it. Each mutant
must make some proof that covers its function fail with a real
counterexample or unproved goal. A surviving mutant means the check is
redundant or unproved; either way it needs a human look.

`run.sh mutants` and the scripts' `--mutants` stay the hand-picked known
bugs. This directory adds the mechanical sweep.

## What is generated

`cscan.py` tokenizes the C (comments, strings and directives handled;
balanced bracket matching, so multi-line conditions are fine) and finds
every `if`/`else if` in a function body or a statement-like `#define` body.
A guard is an `if` whose taken branch returns, jumps (`goto`, or a `break`
or `continue` that leaves the enclosing loop or switch), aborts, calls a
macro that does one of those, sets an error status (`err`/`status`
variables, an `*ERROR*`/`*INVALID*`-style constant, a negative literal) or
clamps a variable the condition tests (`if (n > room) n = room;`).

| class | mutation | default |
|---|---|---|
| `delete` | guard condition replaced by `0` | yes |
| `disjunct` | one top-level `\|\|` operand of a guard replaced by `0` | yes |
| `boundary` | one `<` `<=` `>` `>=` in a guard flipped to its non-strict/strict twin | no |
| `if_other` | condition of a non-guard `if` replaced by `0` | no |

IDs are `file:function:class:hash`, the hash over file, function, the
normalized condition and the edit, so they survive line moves. A repeat of
the same condition in one function gets `~2`, `~3` in source order.
Conditions containing a directive are skipped. Code under `#if` is
included; the runner classifies it per proof (below).

## Owners

`owners` builds, in docker, every registered CBMC target's goto program the
way `run.sh build` does up to contract instrumentation: replaced callees
lose their bodies, unused functions are dropped, function pointers are
resolved. A target owns a mutant when the mutant's function is its
`enforce` function or still has a body reachable from the harness, and the
target's include directory is the mutant's directory. It then runs each
Frama-C script with `wp_common.verify` recorded instead of executed. A
verify call owns a mutant when its generated input has an `if` with the
same normalized condition inside a `-wp-fct` function: the source function
itself, or a WP wrapper the source body was inlined into. A guard in a
macro is owned through the functions that expand it. No owner means no
proof covers that code: `unowned`.

## Running

The runner copies `crates/` and `harness/` (without build output) to a
`mktemp -d` directory, writes the mutant there and runs the owners in
`crushlz-proofs:6.11.0` and `crushlz-frama-period:bookworm` (12 GB each,
at most two containers). CBMC targets use run.sh's own `build` and `prove
--stop-on-fail` on the copy (`PROOF_ROOT`); Frama-C runs the copy's script
with `WP_ONLY` and reads `WP_EVIDENCE_LEDGER`. Owners run cheapest first
and stop at the first kill (`--all-owners` runs them all).

| result | meaning |
|---|---|
| `killed` | an owner failed: CBMC `VERIFICATION FAILED`, or a WP goal unproved without a Timeout verdict |
| `survived` | every owner that compiled the mutant still passed: **review** |
| `survived-timeout` | no kill; some owner hit `PROOF_TIMEOUT` (exit 124/137) or WP timeouts only |
| `malformed` | the mutant did not compile for some owner |
| `not-compiled` | no owner's preprocessed input (CBMC) or generated WP input changed: the guard is under an `#if` branch no proof takes |
| `unowned` | no proof covers the function: **review** |
| `pinned` | a Frama-C script's extraction anchors on the mutated text and cannot run on it; only that script's own `--mutants` can cover the guard |
| `inconclusive` | only gate errors: a CBMC lemma pinned to the producer's sha256, a `wp_common` static gate (extraction, undefined callee) refusing the input, or an instrumentation error |

## Commands

From the repository root:

```sh
M=harness/proofs/mutate/mutate.py
python3 $M gen                      # crates/crushlzfse/csrc; --src DIR... for others
python3 $M hand                     # hand MUTANTS reproduced by generated ones
python3 $M owners                   # docker, a few minutes; rerun after proof changes
python3 $M map                      # counts by class and owner, unowned functions
python3 $M show 'crushlzvn.c:crushlzvn_decode_buffer:delete:c3a276c1'
python3 $M run 'crushlzvn.c:crushlzvn_decode_buffer:delete:c3a276c1'
PROOF_TIMEOUT=20 python3 $M run --class delete --file lzfse_decode_base.c --jobs 2
python3 $M report                   # everything but killed; results.json has all
```

`--engine cbmc|frama` restricts a run to one engine. A `gate_error` owner
fails its gate on the unmutated tree too if the script has not been
updated for the current `wp_common.py`; check with a plain run of the
script before trusting that row.

Output goes to `harness/build/mutate/`. `run` appends to `results.jsonl`
and skips mutants already there unless `--rerun`. `PROOF_TIMEOUT`
(minutes, CBMC), `WP_SCRIPT_TIMEOUT` (seconds per Frama-C script) and
`PROOF_JOBS` pass through to the containers.
