#!/usr/bin/env bash
# Run in a fresh staged Dune source projection of the cut-bridge replay.
set -euo pipefail
date -u +%FT%TZ > start
hostname > host
rocq --version > version
build="$PWD/_build"
dune build --root "$PWD" --build-dir "$build" --display short --no-buffer --cache=disabled -j 8 Bridge/Step2Certificate.vo > build.log 2>&1 || { tail -30 build.log; exit 1; }
args=()
for root in Bridge Hw PTSHw PTSrk PTSrk.SelfConsistency PTSrk.NormalizationComplexity FOL Undecidability PTSrk.Combinatory Interpretation_of_R; do
    if [[ -d "$build/default/$root" ]]; then args+=(-Q "$build/default/$root" "$root"); fi
done
rocq check -o -bytecode-compiler yes "${args[@]}" Bridge.Step2Certificate > kernel.log 2>&1
date -u +%FT%TZ > end
gzip -c kernel.log > kernel.log.gz
sha256sum Bridge/Step2Certificate.v "$build/default/Bridge/Step2Certificate.vo" build.log kernel.log > hashes
tar -czf logs.tgz version host start end hashes build.log kernel.log.gz
tail -10 kernel.log
