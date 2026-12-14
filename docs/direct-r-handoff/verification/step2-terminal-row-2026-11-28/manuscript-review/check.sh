#!/bin/bash
set -eu
cd "$(dirname "$0")"
local_root="${PTSRK_ROOT:-$(git rev-parse --show-toplevel)}"
cache="$local_root/_build/rocq-dev-step2-receiving/default/theories"
bin="$HOME/.local/share/pts-rk-ci/opam/pts-rk-ci/bin"
export PATH="$bin:$PATH"
args=(-Q "$cache" PTSrk -Q "$cache/Interpretation_of_R" Interpretation_of_R -Q "$cache/CombinatoryLogic-rk" PTSrk.Combinatory -Q "$cache/NormalizationComplexity" PTSrk.NormalizationComplexity -Q "$cache/self_consistency" PTSrk.SelfConsistency -Q "$PWD" ManuscriptReview)
rocq compile -q "${args[@]}" CutObstruction.v > cut-compile.log 2>&1 || { tail -14 cut-compile.log; exit 1; }
rocq check -Q "$cache" PTSrk -Q "$cache/Interpretation_of_R" Interpretation_of_R -Q "$cache/CombinatoryLogic-rk" PTSrk.Combinatory -Q "$cache/NormalizationComplexity" PTSrk.NormalizationComplexity -Q "$cache/self_consistency" PTSrk.SelfConsistency -Q "$PWD" ManuscriptReview ManuscriptReview.CutObstruction > cut-check.log 2>&1 || { tail -14 cut-check.log; exit 1; }
tail -2 cut-compile.log
tail -3 cut-check.log
