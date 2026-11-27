#!/bin/sh
# cbmc_owners.sh TARGET...: one TSV line per target:
#   name  status  enforce  replace  functions
# functions = every function with a body reachable from the harness after
# replaced callees lose their bodies, i.e. code the proof actually checks.
. "$(dirname "$0")/cbmc_lib.sh"
for p in "$@"; do
    target_vars "$p"
    d=$(mktemp -d)
    status=ok
    fns=""
    # shellcheck disable=SC2086
    if ! goto-cc $SIGNED_CHAR $defs --function harness -I"$PROOFS" -I"$inc" "$src" \
            -o "$d/a.goto" >"$d/err" 2>&1; then
        status=compile_error
    else
        bodyflags=""
        for f in $rep; do bodyflags="$bodyflags --remove-function-body $f"; done
        # shellcheck disable=SC2086
        goto-instrument $bodyflags --drop-unused-functions "$d/a.goto" "$d/b.goto" >/dev/null 2>&1
        goto-instrument --remove-function-pointers "$d/b.goto" "$d/c.goto" >/dev/null 2>&1 ||
            { cp "$d/b.goto" "$d/c.goto"; status=ok_fp_unresolved; }
        goto-instrument --reachable-call-graph "$d/c.goto" 2>/dev/null |
            sed -n 's/^\([A-Za-z0-9_$]*\) -> \([A-Za-z0-9_$]*\)$/\1\n\2/p' | sort -u >"$d/reach"
        goto-instrument --list-undefined-functions "$d/c.goto" 2>/dev/null | sort -u >"$d/undef"
        fns=$(comm -23 "$d/reach" "$d/undef" | grep -v '^__CPROVER' | tr '\n' ' ')
    fi
    printf '%s\t%s\t%s\t%s\t%s\n' "$p" "$status" "$enf" "$(echo $rep)" "$fns"
done
