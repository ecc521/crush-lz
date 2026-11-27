# Proof gates

Mechanical checks that a passing proof proves the claim. Each one replaces a
kind of human review with a pass/fail result; none needs a solver.

| gate | command | fails when |
|---|---|---|
| Shipping body | `body_match.py` | An enforced function's preprocessed body under the proof defines differs from any primary shipping configuration (arm64 and x86-64-v3 Apple, x86-64 portable, aarch64 Linux), after removing contract annotations and asserts. A `__CPROVER_assume` in codec code also fails. |
| Contract seams | `body_match.py` | A caller's view of a replaced contract differs from the clauses its enforcing target proved. |
| Inventory | `inventory.py --strict` | Results file does not match the tree; a replaced contract has no enforcing target; an enforcing target proves a non-shipping body; a Frama-C proof stands in for a CBMC contract without a bridge (`BRIDGED`); a bodiless function called in a WP run has no enforcing proof. |
| Results in CI | `check_results.py` | The newest `results-*.json` does not cover the current tree, or records any proof or gate not passing. |

```bash
make -C harness proof-gates
```

`body_match.py` preprocesses Apple configurations with the host clang and
the proof and Linux configurations with gcc in `crushlz-proofs:6.11.0`.
Known positive: `lzfse_encode_matches` proves 64-state FSE tables where the
build has 1024. Known clean: `lz4_copy_match`.

`body_match_allow.json` maps a mismatch key (`target:config` or
`caller->callee@enforcer`) to a reason. It starts empty; an entry is a
decision to accept a proof of different code and should say why that is
sound.

The solver-side gates live with their tools: Frama-C smoke tests, goal locks
and mutant rules in `frama/wp_common.py`; CBMC branch coverage in `run.sh`;
generated mutants in `mutate/`.
