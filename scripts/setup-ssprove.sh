#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
SSPROVE_COMMIT=050a84f73fbe73e9730bdb8254029f37327ac0bc
destination=${SSPROVE_HOME:-"$root/tools/ssprove-fstar"}
source=${SSPROVE_REPO:-https://github.com/FStarLang/ssprove-fstar}
if [[ -z "${SSPROVE_REPO:-}" ]] &&
   git -C "$root/../ssprove-fstar" cat-file -e "$SSPROVE_COMMIT^{commit}" 2>/dev/null; then
    source="$root/../ssprove-fstar"
fi
if [[ ! -e "$destination" ]]; then
    git clone --quiet --no-hardlinks --no-checkout "$source" "$destination"
    git -C "$destination" checkout --quiet --detach "$SSPROVE_COMMIT"
fi
if [[ "$(git -C "$destination" rev-parse HEAD)" != "$SSPROVE_COMMIT" ]] ||
   [[ -n "$(git -C "$destination" status --porcelain -- src scripts/toolchain.sh)" ]]; then
    printf 'Expected clean SSProve sources at %s in %s; refusing to overwrite.\n' \
        "$SSPROVE_COMMIT" "$destination" >&2
    exit 1
fi
printf 'SSProve dependency ready at %s\n' "$SSPROVE_COMMIT"
