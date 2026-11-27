# Sourced inside crushlz-proofs: loads run.sh's registry and functions
# (register, build, prove, ...) without its command dispatch. PROOF_ROOT is
# the tree to use; PROOF_WORK its scratch.
lib=$(mktemp)
sed '/^case "\${1:-}" in$/,$d' "$PROOF_ROOT/harness/proofs/run.sh" >"$lib"
grep -q '^build() {' "$lib" || { echo "error: run.sh layout changed; update cbmc_lib.sh" >&2; exit 2; }
# shellcheck disable=SC1090
. "$lib"
set +e

# target_vars NAME: src inc defs enf rep for a registered target.
target_vars() {
    eval src=\$${1}_src inc=\$${1}_inc defs=\$${1}_defs enf=\$${1}_enforce rep=\$${1}_replace
}

# preprocess NAME OUT: the target's translation unit after cpp, no line markers.
preprocess() {
    target_vars "$1"
    # shellcheck disable=SC2086
    gcc -E -P $SIGNED_CHAR $defs -I"$PROOFS" -I"$inc" "$src" >"$2" 2>/dev/null
}
