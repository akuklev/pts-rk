#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$here/../../../.."
out=$(mktemp -d "${TMPDIR:-/tmp}/hilbert-rust.XXXXXX")
out=$(cd "$out" && pwd -P)
printf 'Verification directory %s\n' "$out"
source_file=theories/CombinatoryLogic-rk/hilbert.rs
rustc --version
rustc --edition=2021 -Dwarnings --crate-type lib "$source_file" -o "$out/libhilbert.rlib"
link=(--edition=2021 -Dwarnings --extern "hilbert=$out/libhilbert.rlib")
rustdoc "${link[@]}" --test "$source_file"
rustc "${link[@]}" --test "$here/verify.rs" -o "$out/tests"
"$out/tests"
rustc "${link[@]}" "$here/verify.rs" -o "$out/emit"
"$out/emit" > "$out/HilbertExamples.v"
PTSRK_DEV_BUILD_DIR="$out/build" PTSRK_DEV_LOG_DIR="$out/logs" \
    bash tools/check-rocq-dev.sh theories/CombinatoryLogic-rk/CatalogueHilbert.vo
lib="$out/build/default/theories"
toolchain=${DIRECT_R_LOCAL_HOME:-${XDG_DATA_HOME:-$HOME/.local/share}/pts-rk-ci}
export OPAMROOT="$toolchain/opam" OPAMSWITCH="${DIRECT_R_LOCAL_SWITCH:-pts-rk-ci}"
"$toolchain/bin/opam" exec -- rocq --version
"$toolchain/bin/opam" exec -- rocq compile -q -Q "$lib" PTSrk \
    -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory \
    -Q "$lib/Interpretation_of_R" Interpretation_of_R \
    -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity "$out/HilbertExamples.v"
printf 'Rocq checked %s subject/type pairs.\n' "$(rg -c '^Goal ' "$out/HilbertExamples.v")"
