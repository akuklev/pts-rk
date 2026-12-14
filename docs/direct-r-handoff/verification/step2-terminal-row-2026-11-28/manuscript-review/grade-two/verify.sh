#!/bin/bash
set -eu
cd "$(dirname "$0")"
prefix="$HOME/.local/share/pts-rk-ci/opam/pts-rk-ci"
cache="/Users/akuklev/air/pts-rk/_build/rocq-dev-step2-receiving/default/theories"
export PATH="$prefix/bin:$PATH" OCAMLPATH="$prefix/lib" ROCQLIB="$prefix/lib/coq" ROCQRUNTIMELIB="$prefix/lib/rocq-runtime"
args=(-R "$ROCQLIB/theories" Corelib)
for lib in Ltac2 Stdlib Equations; do args+=(-Q "$ROCQLIB/user-contrib/$lib" "$lib"); done
args+=(-Q "$cache" PTSrk -Q "$cache/NormalizationComplexity" PTSrk.NormalizationComplexity -Q "$PWD" Bridge)
stage() {
  local name="$1" rc=0
  shift
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  printf '%q ' "$@"
  echo
  "$@" > "$name.log" 2>&1 || rc=$?
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  echo "$name exit $rc"
  tail -12 "$name.log"
  return "$rc"
}
rocq --version
shasum -a 256 GradeTwoBridge.v
stage compile rocq compile -q "${args[@]}" GradeTwoBridge.v
stage kernel rocq check -silent -o -bytecode-compiler yes "${args[@]}" Bridge.GradeTwoBridge
shasum -a 256 GradeTwoBridge.vo compile.log kernel.log
