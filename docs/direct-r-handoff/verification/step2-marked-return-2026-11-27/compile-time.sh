#!/bin/bash
set -eu
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam" OPAMSWITCH=pts-rk-ci
base="$PWD/_build/step2-receiving-frame-final/checked-build/default/theories"
src="$1"
logdir="$PWD/_build/marked-callee"
log=$(mktemp "$logdir/check.XXXXXX")
date -u > "$log.start"
code=0
"$HOME/.local/share/pts-rk-ci/bin/opam" exec -- rocq compile -time -Q "$base" PTSrk -Q "$base/Interpretation_of_R" Interpretation_of_R -Q "$base/NormalizationComplexity" PTSrk.NormalizationComplexity -Q "$base/CombinatoryLogic-rk" PTSrk.Combinatory -Q "$base/self_consistency" PTSrk.SelfConsistency -Q "$PWD/_build/marked-callee/overlay" PTSrk.SelfConsistency "$src" > "$log" 2>&1 || code=$?
echo "$code" > "$log.exit"
date -u > "$log.end"
echo "$log"
tail -45 "$log"
exit "$code"
