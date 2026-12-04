#!/usr/bin/env bash
set -euo pipefail
cd /Users/akuklev/air/pts-rk
export PATH=/Users/akuklev/.local/share/pts-rk-ci/bin:$PATH
export OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam
export OPAMSWITCH=pts-rk-ci
audit_logs=docs/direct-r-handoff/verification/bzc-numeral-domain-2026-10-20
audit_build=/tmp/pts-rk-bzc-numerals.odd7Cz
audit_sources=(
  theories/BZC_model/MaterialNumeralDomain.v
  theories/BZC_model/MaterialIterationTotality.v
  theories/BZC_model/MaterialNumeralTripling.v
  theories/BZC_model/NumeralDomainAgreement.v
  theories/BZC_model/dune tools/ci-check-direct-r.sh
)
run_logged() {
  local audit_stage=$1
  shift
  printf '%q ' "$@" > "$audit_logs/$audit_stage-command.txt"
  printf '\n' >> "$audit_logs/$audit_stage-command.txt"
  local audit_status=0
  "$@" > "$audit_logs/$audit_stage.log" 2>&1 || audit_status=$?
  printf '%s\n' "$audit_status" > "$audit_logs/$audit_stage-exit-code.txt"
  printf '%s: exit %s\n' "$audit_stage" "$audit_status"
  return "$audit_status"
}
run_logged version opam exec -- rocq c --version
run_logged source-before shasum -a 256 "${audit_sources[@]}"
run_logged fresh-build opam exec -- dune build -j 2 --build-dir="$audit_build" \
  @theories/ZFC_model/audit @theories/BZC_model/audit
audit_paths=(
  -Q "$audit_build/default/vendor/zfc" ZFC
  -Q "$audit_build/default/theories" PTSrk
  -Q "$audit_build/default/theories/NormalizationComplexity" PTSrk.NormalizationComplexity
  -Q "$audit_build/default/theories/ZFC_model" PTSrkModel
  -Q "$audit_build/default/theories/BZC_model" PTSrkBZCModel
)
run_logged public-types opam exec -- rocq c "${audit_paths[@]}" \
  -o "$audit_build/AUDIT.vo" "$audit_logs/AUDIT.v"
run_logged kernel opam exec -- rocq check -silent -o "${audit_paths[@]}" \
  PTSrk.Ranks PTSrkModel.ModelSoundness PTSrkBZCModel.MaterialNumeralDomain \
  PTSrkBZCModel.MaterialIterationTotality PTSrkBZCModel.MaterialNumeralTripling \
  PTSrkBZCModel.NumeralDomainAgreement
run_logged core-kernel opam exec -- rocq check -silent -o \
  -Q "$audit_build/default/theories" PTSrk PTSrk.Ranks
run_logged core-comparison cmp \
  docs/direct-r-handoff/verification/bzc-separation-2026-10-20/core-baseline-kernel.log \
  "$audit_logs/core-kernel.log"
run_logged ci-shell bash -n tools/ci-check-direct-r.sh
run_logged frozen-zfc git diff --exit-code ffa7131 -- theories/ZFC_model
run_logged static bash "$audit_logs/STATIC.sh"
run_logged source-after shasum -a 256 "${audit_sources[@]}"
run_logged source-stability cmp "$audit_logs/source-before.log" "$audit_logs/source-after.log"
