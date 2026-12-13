#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build="${1:-_build/kernels}"
mkdir -p "$build"
stage=$(mktemp -d "$build/.jar.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
export PYTHONPATH="${LITERATE_KOTLIN_DIR:-$HOME/air/Literate_Kotlin}${PYTHONPATH:+:$PYTHONPATH}"
for unit in checker elaborator; do
    python3 -m literate_kotlin.cli --extract-only --jvm-records -o "$build" "$unit.lkt"
    # The pinned tangler leaves Term's inherited "volume: expression" in the JVM output.
    # Expand it to a stored property, including the Nat type for literal initializers.
    # Its nested expression-bodied reader also needs Kotlin's definition sign and recursive result type.
    sed -E -e 's/System\.in([^[:alnum:]_]|$)/System.`in`\1/g' \
        -e '/^sealed interface Term \{$/,/^\}$/ {
            s/^(    fun read\(s : DataInputStream\)) ==? when /\1 : Term = when /
            s/^    volume: ([0-9]+)$/    override val volume : Nat = Nat(\1)/
            s/^    volume: /    override val volume = /
        }' \
        -e '/^fun .*: Nat \{$/,/^\}/s/^([[:space:]]*return )([0-9]+)$/\1Nat(\2)/' \
        "$build/$unit.kt" > "$stage/$unit.kt"
    python3 tools/constructor-tags.py "$unit.lkt" "$stage/$unit.kt"
    mv "$stage/$unit.kt" "$build/$unit.kt"
    # Project an @Main application class to the JVM's file-level entry point.
    app=$(sed -nE 's/^@Main class ([[:alpha:]_][[:alnum:]_]*) : Application \{.*/\1/p' "$build/$unit.kt")
    if [[ -n $app ]]; then
        printf '\nfun main() = launch { %s() }\n' "$app" >> "$build/$unit.kt"
    fi
    wat2wasm "$unit.wat" -o "$build/$unit.wasm"
done
"${KOTLINC:-kotlinc}" -Werror "$build/checker.kt" "$build/elaborator.kt" \
    tools/Main.kt tools/Nat.kt -include-runtime -d "$stage/kernels.jar"
jar --update --file "$stage/kernels.jar" --main-class ptsrk.explicit.cli.MainKt
mv "$stage/kernels.jar" "$build/kernels.jar"
