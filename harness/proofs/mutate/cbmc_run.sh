#!/bin/sh
# cbmc_run.sh FILE TARGET...: run each target on the mutant FILE.mutant.
# Prints one TSV line per target: name  status  detail
#   status: killed timeout survived not_compiled compile_error
#           instrument_error stale_lemma error
# A target whose preprocessed source the mutant does not change is
# not_compiled (the guard is under an #if branch that target does not take).
# Stops at the first kill unless ALL_OWNERS=1.
. "$(dirname "$0")/cbmc_lib.sh"
file=$1; shift
W=$(mktemp -d)
for p in "$@"; do preprocess "$p" "$W/$p.orig.i"; done
cp "$file" "$W/pristine" && cp "$file.mutant" "$file"
for p in "$@"; do
    preprocess "$p" "$W/$p.mut.i"
    if [ -s "$W/$p.orig.i" ] && cmp -s "$W/$p.orig.i" "$W/$p.mut.i"; then
        printf '%s\tnot_compiled\t\n' "$p"; continue
    fi
    out="$W/$p"
    if ! build "$p" "$out" >"$out.build.err" 2>&1; then
        if grep -q 'error: regenerate\|statement changed' "$out.build.err"; then st=stale_lemma
        elif [ ! -s "$out.1.goto" ]; then st=compile_error
        else st=instrument_error; fi
        printf '%s\t%s\t%s\n' "$p" "$st" "$(grep -m1 -i 'error' "$out.build.err" | tr '\t' ' ' | cut -c1-200)"
        continue
    fi
    start=$(date +%s)
    prove "$p" "$out" --stop-on-fail
    rc=$(cat "$out.exit")
    secs=$(( $(date +%s) - start ))
    if grep -q '^VERIFICATION FAILED' "$out.log"; then
        why=$(grep -A3 '^Violated property' "$out.log" | sed -n '3,4s/^ *//p' | paste -sd ' ' - | tr '\t' ' ' | cut -c1-200)
        printf '%s\tkilled\t%ss: %s\n' "$p" "$secs" "$why"
        [ "${ALL_OWNERS:-0}" = 1 ] || break
    elif [ "$rc" = 124 ] || [ "$rc" = 137 ]; then
        printf '%s\ttimeout\t%ss: exit %s\n' "$p" "$secs" "$rc"
    elif grep -q '^VERIFICATION SUCCESSFUL' "$out.log"; then
        printf '%s\tsurvived\t%ss: %s\n' "$p" "$secs" "$(stats "$out.log")"
    else
        printf '%s\terror\t%ss: exit %s: %s\n' "$p" "$secs" "$rc" "$(tail -n 1 "$out.log" | tr '\t' ' ' | cut -c1-200)"
    fi
done
cp "$W/pristine" "$file"
