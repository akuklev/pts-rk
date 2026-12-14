#!/usr/bin/env bash
# Focused private replay using the split PTS cache from the native-Hw build.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$src" rev-parse --show-toplevel)
objects=${PTS_SPLIT_OBJECTS:-"$repo/_build/hw-nov30/combined-fixed-0/_build/default"}
switch=${PTSRK_SWITCH_PREFIX:-"$HOME/.local/share/pts-rk-ci/opam/pts-rk-ci"}
export PATH="$switch/bin:$PATH" OCAMLPATH="$switch/lib"
work=$(mktemp -d "$repo/_build/step3-classifier.XXXXXXXX")
printf 'Receipt directory %s\n' "$work"
mkdir "$work/HRealization" "$work/ClassifierTest"
cd "$work"
args=(-Q "$objects/PTSrk" PTSrk -Q "$objects/Interpretation_of_R" Interpretation_of_R
      -Q "$objects/Interpretation_of_R.functional" Interpretation_of_R.functional
      -Q "$work/HRealization" HRealization -Q "$work/ClassifierTest" ClassifierTest)
run() {
  local name=$1 status=0
  shift
  {
    printf '%s ' "$(date -u +%FT%TZ)"
    printf '%q ' "$@"
    printf '\n'
  } >> commands.log
  "$@" > "$name.log" 2>&1 || status=$?
  printf '%s %s exit=%s\n' "$(date -u +%FT%TZ)" "$name" "$status" >> commands.log
  if (( status != 0 )); then tail -20 "$name.log"; return "$status"; fi
}
run version rocq --version
for unit in DirectRCodes DirectRFirstOrder DirectRFoundations; do
  cmp "$objects/Interpretation_of_R.functional/$unit.v" "$repo/theories/Interpretation_of_R/functional/$unit.v"
done
cp "$src/../HRealization/HInterpretWFDomain.v" HRealization/
for unit in Observation Admission Comparison; do cp "$src/$unit.v" ClassifierTest/; done
for file in HRealization/HInterpretWFDomain ClassifierTest/{Observation,Admission,Comparison}; do
  name=${file##*/}
  run "$name" rocq compile -q "${args[@]}" "$file.v"
  test "$(grep -c '^Closed under the global context$' "$name.log")" -eq "$(grep -c '^Print Assumptions ' "$file.v")"
  shasum -a 256 "$file.v" "$file.vo" >> sha256.txt
done
run kernel rocq check -o -bytecode-compiler yes "${args[@]}" ClassifierTest.Comparison
grep -q '^Modules were successfully checked$' kernel.log
sed -n '/^CONTEXT SUMMARY/,$p' kernel.log > context.txt
test -s context.txt
if [[ -n ${PTSRK_PRISTINE_CONTEXT:-} ]]; then run pristine diff -u "$PTSRK_PRISTINE_CONTEXT" context.txt; fi
# Link the exact target in the previously built native-Hw closure.
for ns in AppendixA AtLevel Bridge FOL Fragments Hw NTCompat NativeTransfer PTSHw \
  PTSrk.NormalizationComplexity PTSrk.SelfConsistency Robinson Undecidability; do
  args+=(-Q "$objects/$ns" "$ns")
done
cmp "$src/../NativeTransfer/AtFiniteLevel.v" "$objects/AtLevel/AtFiniteLevel.v"
cmp "$src/../NativeTransfer/PTSTransfer.v" "$objects/NativeTransfer/PTSTransfer.v"
cmp "$src/../Robinson/ModelDiagram.v" "$objects/Robinson/ModelDiagram.v"
cp "$src/FiniteLevel.v" ClassifierTest/
run FiniteLevel rocq compile -q "${args[@]}" ClassifierTest/FiniteLevel.v
test "$(grep -c '^Closed under the global context$' FiniteLevel.log)" -eq 3
shasum -a 256 ClassifierTest/FiniteLevel.{v,vo} >> sha256.txt
run native-client rocq check -bytecode-compiler yes "${args[@]}" -norec ClassifierTest.FiniteLevel
grep -q '^Modules were successfully checked$' native-client.log
tail -3 commands.log
