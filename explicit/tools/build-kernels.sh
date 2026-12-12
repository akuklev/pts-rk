#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build="${1:-_build/kernels}"
mkdir -p "$build"
export PYTHONPATH="${LITERATE_KOTLIN_DIR:-$HOME/air/Literate_Kotlin}${PYTHONPATH:+:$PYTHONPATH}"
for unit in checker elaborator; do
    python3 -m literate_kotlin.cli --extract-only --jvm-records -o "$build" "$unit.lkt"
    # Project an @Main application class to the JVM's file-level entry point.
    app=$(sed -nE 's/^@Main class ([[:alpha:]_][[:alnum:]_]*) : Application \{.*/\1/p' "$build/$unit.kt")
    if [[ -n $app ]]; then
        printf '\nfun main() = launch { %s() }\n' "$app" >> "$build/$unit.kt"
    fi
    wat2wasm "$unit.wat" -o "$build/$unit.wasm"
done
dep=$(python3 tools/fastutil.py resolve "$build/deps")
stage=$(mktemp -d "$build/.jar.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
"${KOTLINC:-kotlinc}" -Werror -cp "$dep" "$build/checker.kt" "$build/elaborator.kt" \
    tools/Main.kt tools/Int32List.kt -include-runtime -d "$stage/kernels.jar"
jar --update --file "$stage/kernels.jar" --main-class ptsrk.explicit.cli.MainKt
python3 tools/fastutil.py bundle "$dep" "$stage/kernels.jar"
mv "$stage/kernels.jar" "$build/kernels.jar"
