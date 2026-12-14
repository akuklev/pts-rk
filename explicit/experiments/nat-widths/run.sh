#!/usr/bin/env bash
# Run after make -C explicit kernels, with the same Kotlin, Java and WABT on PATH.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
export XPR6_PROJECT="${XPR6_PROJECT:-$here/../..}"
work=$(mktemp -d)
echo "Benchmark directory: $work"
python3 "$here/prepare.py" "$work" > "$work/size.json"
wat2wasm "$XPR6_PROJECT/checker.wat" -o "$work/baseline.wasm"
cmp "$work/baseline.wasm" "$XPR6_PROJECT/bin/checker.wasm"
"${KOTLINC:-kotlinc}" "$work"/baseline/*.kt "$work"/compact/*.kt -include-runtime -d "$work/checkers.jar"
javac -cp "$work/checkers.jar" -d "$work" "$here/JvmBench.java"
bench_jvm() {
  java -Xms256m -Xmx256m -cp "$work:$work/checkers.jar" JvmBench "$work" "$1" > "$work/jvm-$1.csv"
}
for round in 1 2 3; do
  for mode in preloaded stdin; do
    node "$here/wasm.mjs" "$work" "$mode" "$round" > "$work/$mode-$round.csv"
  done
  bench_jvm "$round"
done
for round in 1 2 3; do
  node "$here/wasm.mjs" "$work" elaborate "$round" > "$work/elaborate-$round.csv"
done
for round in 4 5 6 7 8 9; do bench_jvm "$round"; done
