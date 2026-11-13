#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname -- "$0")"
root=$(CDPATH= cd ../../.. && pwd)
ssprove=${SSPROVE_HOME:-"$root/tools/ssprove-fstar"}
log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
for test in tests/negative/*.fst; do
    if bash ./fstar.sh --include "$ssprove/src" --include . \
        --include tests/negative --cache_dir _cache \
        --already_cached Prims,FStar "$test" >"$log" 2>&1; then
        printf 'ERROR: accepted negative regression %s.\n' "$test" >&2
        exit 1
    fi
    if ! grep -Fq "Error 19 at $(basename "$test")" "$log"; then
        cat "$log" >&2
        printf 'Negative test %s failed for an unexpected reason.\n' "$test" >&2
        exit 1
    fi
    printf 'Negative regression rejected as expected: %s\n' "$test"
done
