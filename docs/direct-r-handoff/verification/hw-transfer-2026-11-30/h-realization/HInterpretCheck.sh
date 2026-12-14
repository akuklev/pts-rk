#!/usr/bin/env bash
set -euo pipefail
evidence=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$evidence" rev-parse --show-toplevel)
hw=${HW_ROCQ_SOURCES:-"$repo/_build/hw-nov30/work/roots/repository/rocq"}
export PATH="${DIRECT_R_LOCAL_HOME:-$HOME/.local/share/pts-rk-ci}/opam/${DIRECT_R_LOCAL_SWITCH:-pts-rk-ci}/bin:$PATH"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/HInterpret.XXXXXX")
cd "$scratch"
scratch=$(pwd -P)
mkdir -p hw/generated pristine
printf 'Fresh build and full logs in %s\nRepository %s\n' "$scratch" "$(git -C "$repo" rev-parse HEAD)"
rocq --version
ocamlc -version
dune --version
uname -sm
stage() {
  local name=$1 status=0
  shift
  printf '%s ' "$(date -u '+%FT%TZ')"
  printf '%q ' "$@"
  printf '\n'
  "$@" > "$name.log" 2>&1 || status=$?
  printf '%s exit=%s log=%s.log\n' "$(date -u '+%FT%TZ')" "$status" "$name"
  if ((status != 0)); then tail -20 "$name.log"; return "$status"; fi
}

# Copy source only. The historical 9.0.1 objects must never enter the 9.2 loadpath.
hw_modules=(Syntax Hilbert Theories BinaryCodec SyntaxCodec ProofCode
  RelationalInterpretation HInterpretation ArithmeticGraphs BitAccess ArithmeticSemantics
  ComputationTraces TraceFormulas SuperexponentialCut EAInterpretation
  generated/ForwardCandidateCertificates generated/HFullNatGraphSyntax)
for m in "${hw_modules[@]}"; do
  cp "$hw/$m.v" "hw/$m.v"
  shasum -a 256 "hw/$m.v"
  stage "${m##*/}" rocq compile -q -Q hw Hw "hw/$m.v"
done

pts="$scratch/pts/default/theories"
stage build-pts dune build --root "$repo" --build-dir "$scratch/pts" --display=quiet -j 2 \
  theories/Interpretation_of_R/DirectRCheck.vo theories/Interpretation_of_R/DirectRStructural.vo
pts_args=(-Q "$pts" PTSrk -Q "$pts/Interpretation_of_R" Interpretation_of_R)
for m in HInterpretCertificate HInterpretExamples HInterpretWFDomain; do
  cp "$evidence/$m.v" .
  shasum -a 256 "$m.v"
  stage "$m" rocq compile -q -Q hw Hw "${pts_args[@]}" "$m.v"
  reports=$(awk '/^Closed under the global context$/{n++} END{print n+0}' "$m.log")
  expected=$(awk '/^Print Assumptions /{n++} END{print n+0}' "$m.v")
  test "$reports" -eq "$expected"
  printf '%s closed assumption reports for %s\n' "$reports" "$m"
done
stage kernel rocq check -o -bytecode-compiler yes -Q hw Hw "${pts_args[@]}" \
  HInterpretExamples HInterpretCertificate HInterpretWFDomain

baseline=723cf2ec61c737ae82ba33d2e7db44f650122b0e
stage archive git -C "$repo" archive --output="$scratch/pristine.tar" "$baseline"
stage extract tar -xf "$scratch/pristine.tar" -C pristine
stage build-pristine dune build --root pristine --build-dir "$scratch/upstream" \
  --display=quiet -j 2 theories/Ranks.vo
stage kernel-pristine rocq check -o -bytecode-compiler yes \
  -Q "$scratch/upstream/default/theories" PTSrk PTSrk.Ranks
for k in kernel kernel-pristine; do
  rg -q '^Modules were successfully checked$' "$k.log"
  sed -n '/^CONTEXT SUMMARY/,$p' "$k.log" > "$k.summary"
  test -s "$k.summary"
done
stage compare diff -u kernel-pristine.summary kernel.summary
cat kernel.summary
printf 'PASS\n'
