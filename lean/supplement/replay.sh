#!/bin/sh
# Check the local sources against a prebuilt mathlib, without fetching anything.
set -eu
cd "$(dirname "$0")"
packages=${1:?Pass the absolute path to the built .lake/packages directory}
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
build=$(mktemp -d ./.replay.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
LEAN_PATH="$build"
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
# A restricted shell may already run at niceness 10.
level=$(python3 -c 'import os; print(os.getpriority(os.PRIO_PROCESS, 0))' 2>/dev/null || echo 0)
run_lean() {
  if [ "$level" -ge 10 ]; then
    "$lean" -j1 "$@"
  else
    nice -n "$((10-level))" "$lean" -j1 "$@"
  fi
}
run_lean --version
for module in Dyadic Martingale Interpolation SquareFunction SlopeChange Survival Variation Maximal BadStarts Unmarked; do
  echo "Checking $module.lean"
  run_lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
