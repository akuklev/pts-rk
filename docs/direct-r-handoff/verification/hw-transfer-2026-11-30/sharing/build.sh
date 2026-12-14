#!/usr/bin/env bash
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
files="$repo/docs/direct-r-handoff/verification/hw-transfer-2026-11-30/sharing"
run=${1:?scratch directory required}
mkdir -p "$run"
cd "$run"
export PATH="$HOME/.local/share/pts-rk-ci/opam/pts-rk-ci/bin:$PATH"
hw="$repo/_build/hw-nov30/work/roots/repository/rocq"
bridge="$repo/_build/hw-nov30/bridge"
pts="$repo/_build/rocq-dev-step2-receiving/default/theories/self_consistency"
flags=(-q -w -overriding-logical-loadpath -Q "$pts/.." PTSrk -Q "$pts/../CombinatoryLogic-rk" PTSrk.Combinatory -Q "$pts/../NormalizationComplexity" PTSrk.NormalizationComplexity -Q "$pts/../Interpretation_of_R" Interpretation_of_R -Q "$bridge/Hw" Hw -Q "$bridge/local" PTSHw -Q "$pts" PTSrk.SelfConsistency -Q . '')
date -u
rocq --version
ocamlopt -version
# Standalone build of the original generic declarations. The remaining two
# corollaries in Hw concern full NAT and the separate ConPredH sentence.
sed -e 's/From Hw Require Import Syntax FullNATInterpretation HConsistencyPredicate\./From Hw Require Import Syntax./' \
    -e '/^Theorem cts_full_nat_exact/,$d' "$hw/ConsistencyTargetSharing.v" > HwSharingCore.v
cp "$files/PTSPlan.v" .
rocq compile "${flags[@]}" HwSharingCore.v
rocq compile "${flags[@]}" PTSPlan.v
cp "$files/ExtractInput.v" .
rocq compile "${flags[@]}" ExtractInput.v
cp "$files"/{dag,render,literal,run}.ml .
python3 "$files/prepare.py" "$hw/.."
ocamlopt -w -a -o check consistency_target_sharing.mli consistency_target_sharing.ml \
    alpha.ml render.ml literal.ml dag.ml input.mli input.ml reference.mli reference.ml expected.mli expected.ml reader.ml run.ml
(ulimit -t 120; ./check)
(ulimit -t 120; rocq check -o -bytecode-compiler yes "${flags[@]:3}" PTSPlan ExtractInput) > kernel.log 2>&1
tail -18 kernel.log
shasum -a 256 encoded-C.cts
date -u
