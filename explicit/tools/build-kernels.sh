#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build="${1:-_build/kernels}"
mkdir -p "$build"
export PYTHONPATH="${LITERATE_KOTLIN_DIR:-$HOME/air/Literate_Kotlin}${PYTHONPATH:+:$PYTHONPATH}"
for unit in checker elaborator; do
    python3 -m literate_kotlin.cli --extract-only --jvm-records -o "$build" "$unit.lkt"
    wat2wasm "$unit.wat" -o "$build/$unit.wasm"
done
"${KOTLINC:-kotlinc}" -Werror "$build/checker.kt" "$build/elaborator.kt" tools/Main.kt -include-runtime -d "$build/kernels.jar"
jar --update --file "$build/kernels.jar" --main-class ptsrk.explicit.cli.MainKt
