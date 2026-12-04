#!/usr/bin/env bash
set -euo pipefail
cd /Users/akuklev/air/pts-rk
git diff --check -- theories/BZC_model AGENTS.md \
  docs/direct-r-handoff/BUILD.md docs/direct-r-handoff/STATE.md \
  docs/direct-r-handoff/DECISIONS.md tools/ci-check-direct-r.sh
printf 'Scoped diff whitespace check passed.\n'
bzc_target_count=0
for bzc_source in theories/BZC_model/*.v; do
  if ! rg -Fq "${bzc_source%.v}.vo" tools/ci-check-direct-r.sh; then
    printf 'Missing CI target: %s\n' "$bzc_source"
    exit 1
  fi
  bzc_target_count=$((bzc_target_count + 1))
done
printf '%s BZC module targets present in staged CI.\n' "$bzc_target_count"
if rg -n '\b(Admitted|admit|Abort|Axiom|Parameter)\b|Unset (Guard|Universe|Positivity) Checking' \
  theories/BZC_model/MaterialNumeralDomain.v theories/BZC_model/MaterialIterationTotality.v \
  theories/BZC_model/MaterialNumeralTripling.v theories/BZC_model/NumeralDomainAgreement.v; then
  exit 1
else
  scan_status=$?
  test "$scan_status" -eq 1
fi
printf 'No admissions, aborted proofs, axiom/parameter declarations or unsafe flags in the new modules.\n'
