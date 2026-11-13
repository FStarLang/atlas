#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
ssprove=${SSPROVE_HOME:-"$root/tools/ssprove-fstar"}
pin=$(sed -n 's/^SSPROVE_COMMIT=//p' "$root/scripts/setup-ssprove.sh")
if [[ ! -d "$ssprove/src" ]] ||
   [[ "$(git -C "$ssprove" rev-parse HEAD)" != "$pin" ]] ||
   [[ -n "$(git -C "$ssprove" status --porcelain -- src scripts/toolchain.sh)" ]]; then
    printf 'Missing or modified pinned SSProve dependency; run bash scripts/setup-ssprove.sh.\n' >&2
    exit 1
fi
. "$ssprove/scripts/toolchain.sh"
compiler=${FSTAR_EXE:-"$root/tools/everparse/opt/FStar/bin/fstar.exe"}
# Source builds of the nightly commit report a development version string.
version=$("$compiler" --version)
if ! printf '%s\n' "$version" | grep -Fx "commit=$FSTAR_COMMIT" >/dev/null; then
    printf 'Expected F* commit %s (%s), got:\n%s\n' \
        "$FSTAR_COMMIT" "$FSTAR_VERSION" "$version" >&2
    exit 1
fi
exec "$compiler" "$@"
