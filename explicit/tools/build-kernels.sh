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
    # Imported Sort constructors also need a Nat literal in the elaborator.
    # Supply the checker’s implicit Literate Kotlin names in generated JVM Kotlin.
    sed -E -e '/^package ptsrk\.explicit\.checker$/a\
\
import ptsrk.explicit.cli.Nat\
import ptsrk.explicit.cli.toNat\
import ptsrk.explicit.cli.get\
import ptsrk.explicit.cli.minus
        ' -e 's/System\.in([^[:alnum:]_]|$)/System.`in`\1/g' \
        -e '/^sealed interface Term \{$/,/^\}$/ {
            s/^    volume: ([0-9]+)$/    override val volume : Nat = Nat(\1)/
            s/^    volume: /    override val volume = /
        }' \
        -e '/^fun .*: Nat \{$/,/^\}/s/^([[:space:]]*return )([0-9]+)$/\1Nat(\2)/' \
        -e '/^  is Sort -> /s/Sort\(0\)/Sort(Nat.ZERO)/g' \
        "$build/$unit.kt" > "$stage/$unit.kt"
    python3 tools/project-jvm.py "$unit.lkt" "$stage/$unit.kt"
    mv "$stage/$unit.kt" "$build/$unit.kt"
    wat2wasm "$unit.wat" -o "$build/$unit.wasm"
done
"${KOTLINC:-kotlinc}" -Werror "$build/checker.kt" "$build/elaborator.kt" \
    tools/Main.kt tools/Nat.kt -include-runtime -d "$stage/kernels.jar"
jar --update --file "$stage/kernels.jar" --main-class ptsrk.explicit.cli.MainKt
mv "$stage/kernels.jar" "$build/kernels.jar"
