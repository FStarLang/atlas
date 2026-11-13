#!/usr/bin/env bash
# Clone hacl-pulse (https://github.com/FStarLang/hacl-pulse) at the pinned
# commit and build its C distribution, dist/Hacl.c and dist/Hacl.h, with the F*
# from the EverParse toolchain (scripts/build-everparse.sh must run first).
#
# hacl-pulse does not commit dist/: `make extract` extracts it with Custard.
# This setup uses ADMIT=1 for dependency caches, not a fresh proof audit.
# The atlas Makefile compiles dist/Hacl.c
# together with c/Hacl_Random.c (the platform entropy shim) and never re-runs
# hacl-pulse's own make.  TLS13.Crypto calls hacl-pulse from Pulse, so the
# Makefile also needs the checked files in obj/cache and the Custard unit
# interface obj/build/Hacl.cui that extraction links against: keep them.
set -euo pipefail

HACL_PULSE_REPO="${HACL_PULSE_REPO:-https://github.com/FStarLang/hacl-pulse}"
# Pinned hacl-pulse commit (olympus branch). Build it with Atlas's common
# FSTAR_COMMIT from scripts/build-everparse.sh; the upstream .fstar-nightly
# may name an older compiler. The build always checks out this exact commit.
HACL_PULSE_COMMIT="${HACL_PULSE_COMMIT:-da2614194222fa1643973ba59df4db969ce525cd}"

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
HACL_PULSE_HOME="${HACL_PULSE_HOME:-$repo_root/tools/hacl-pulse}"
EVERPARSE_HOME="${EVERPARSE_HOME:-$repo_root/tools/everparse}"
FSTAR_EXE="${FSTAR_EXE:-$EVERPARSE_HOME/opt/FStar/bin/fstar.exe}"
jobs="${JOBS:-$(nproc 2>/dev/null || echo 4)}"

dist="$HACL_PULSE_HOME/dist"
stamp="$dist/.commit"
compiler_stamp="$dist/.fstar-commit"

if [ ! -x "$FSTAR_EXE" ]; then
  echo "No F* at $FSTAR_EXE; run scripts/build-everparse.sh first" >&2
  exit 1
fi
compiler_commit=$("$FSTAR_EXE" --version | sed -n 's/^commit=//p')
if [ -z "$compiler_commit" ]; then
  echo "Could not identify the F* commit at $FSTAR_EXE" >&2
  exit 1
fi

if [ -f "$dist/Hacl.c" ] && [ -f "$dist/Hacl.h" ] && [ -f "$stamp" ] &&
   [ "$(cat "$stamp")" = "$HACL_PULSE_COMMIT" ] &&
   [ -f "$compiler_stamp" ] && [ "$(cat "$compiler_stamp")" = "$compiler_commit" ]; then
  echo "hacl-pulse dist already built at $HACL_PULSE_COMMIT with F* $compiler_commit in $dist"
  exit 0
fi

if [ ! -d "$HACL_PULSE_HOME/.git" ]; then
  echo "Cloning hacl-pulse ($HACL_PULSE_REPO) into $HACL_PULSE_HOME ..."
  mkdir -p "$(dirname "$HACL_PULSE_HOME")"
  git clone "$HACL_PULSE_REPO" "$HACL_PULSE_HOME"
else
  echo "Updating existing hacl-pulse checkout in $HACL_PULSE_HOME ..."
  git -C "$HACL_PULSE_HOME" remote set-url origin "$HACL_PULSE_REPO"
  git -C "$HACL_PULSE_HOME" fetch origin
fi

echo "Checking out pinned hacl-pulse commit $HACL_PULSE_COMMIT ..."
git -C "$HACL_PULSE_HOME" checkout --quiet "$HACL_PULSE_COMMIT"
rm -f "$stamp"
if [ ! -f "$compiler_stamp" ] || [ "$(cat "$compiler_stamp")" != "$compiler_commit" ]; then
  if [ -d "$HACL_PULSE_HOME/obj/cache" ]; then
    find "$HACL_PULSE_HOME/obj/cache" -maxdepth 1 -type f -name '*.checked' -delete
  fi
fi

echo "Preparing and extracting hacl-pulse (make extract -j$jobs ADMIT=1) ..."
make -C "$HACL_PULSE_HOME" -j"$jobs" extract FSTAR_EXE="$FSTAR_EXE" ADMIT=1

for f in "$dist/Hacl.c" "$dist/Hacl.h" "$HACL_PULSE_HOME/c/Hacl_Random.c" \
         "$HACL_PULSE_HOME/obj/build/Hacl.cui"; do
  if [ ! -f "$f" ]; then
    echo "hacl-pulse build did not produce $f" >&2
    exit 1
  fi
done
echo "$HACL_PULSE_COMMIT" > "$stamp"
echo "$compiler_commit" > "$compiler_stamp"

echo "hacl-pulse C distribution ready in $dist"
