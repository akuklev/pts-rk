#!/bin/bash
set -eu
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam" OPAMSWITCH=pts-rk-ci
base=/private/var/folders/9k/7fld8zj96njgmc7n_4cm_fk00000gq/T/pts-rk-step2-f9h0a7jg/current-build/default/theories
src="$1"
logdir="$PWD/_build/step2-receiving-scratch"
log=$(mktemp "$logdir/check.XXXXXX")
date -u > "$log.start"
code=0
"$HOME/.local/share/pts-rk-ci/bin/opam" exec -- rocq compile -Q "$base" PTSrk -Q "$base/Interpretation_of_R" Interpretation_of_R -Q "$base/NormalizationComplexity" PTSrk.NormalizationComplexity -Q "$base/CombinatoryLogic-rk" PTSrk.Combinatory -Q "$base/self_consistency" PTSrk.SelfConsistency -Q "$PWD/_build/step2-receiving-scratch/overlay" PTSrk.SelfConsistency "$src" > "$log" 2>&1 || code=$?
echo "$code" > "$log.exit"
date -u > "$log.end"
echo "$log"
tail -45 "$log"
exit "$code"
