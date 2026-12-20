#!/bin/sh
# Run from a source-only unpacking or the local project checkout.
set -eu
cd "$(dirname "$0")"
if [ -x .tools/lean-4.24.0-darwin_aarch64/bin/lean ]; then
  PATH="$PWD/.tools/lean-4.24.0-darwin_aarch64/bin:$PATH"
  export PATH
fi
unset LEAN_PATH
version=$(lean --version)
case "$version" in
  *"version 4.24.0,"*) echo "$version" ;;
  *) echo "Expected Lean 4.24.0; found $version" >&2; exit 1 ;;
esac
lake build Balance_Game
lake env lean -DwarningAsError=true Checks.lean
LEAN_ABORT_ON_PANIC=1 lake env lean --run Recheck.lean
