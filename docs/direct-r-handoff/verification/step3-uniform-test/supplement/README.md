# Final Step 3 supplement

All eight frozen sources and the independent `StepThreeAudit.Additions` probe passed on the core's repaired selector and PTS ABI. The kernel covered 5,138 libraries, checked 11 directly and matched the other 5,127 to the sealed core. The fresh pristine context matched and all 28 named reports closed. The receipt SHA-256 is `129bd47fcb8e885d2d77d96f6e1a093d713432d27e3b630b7f62c3e1f7647c12`. [Receipt](receipt.json) · [Nine focused sources](sources.tar.gz) · [Kernel, exact source pins and probes](evidence.tar.gz) · [Core predecessor](../receipt.json)

- `UniformLogic.StandardCapacity.from_level` proves inside R, for each external natural `k`, arbitrary ambient sequent `G` and arbitrary R term `z`, that a deduction of `level (numeral k) z` yields a deduction of `z = numeral (tower (S k))`. The independent probe specializes this to an R deduction of `¬level 4 4`. `CarrierTest` also covers the former zero-register fault. [Focused sources](sources.tar.gz)
- `UniformEmpty.Endpoint.empty_PTS` and `separation_PTS` provide original PTS inhabitants at the functional R translations of the two indicated sentences. On the finite branch a single boundary and capacity enclose the entire translation. The positive tests cover the admitted numeral zero and the specified separation claim. [Focused sources](sources.tar.gz)
- `UniformBoundary.Henkin.compact_model` takes explicit double-negation elimination. It returns one external H setoid model realizing every standard numeral at every valuation and satisfying `full_nat_translation 0 encoded_C` at every valuation. Every finite list of representatives misses a carrier element up to the model's equality. Syntactic realization of reached Henkin-branch axioms inside R remains open. [Focused sources](sources.tar.gz)

## Replay

The independent source probe compiled over the final supplement map. To rerun it on this checkout, use the core toolchain directions, extract the small source archive into a fresh directory, and use the following command from the repository root.

```sh
e=docs/direct-r-handoff/verification/step3-uniform-test/supplement
w=$(cat _build/step3-uniform-audit-path)
r=$(mktemp -d)
tar -xzf "$e/sources.tar.gz" -C "$r"
python3 "$w/addendum/rocq.py" compile -q -Q "$r/StepThreeAudit" StepThreeAudit "$r/StepThreeAudit/Additions.v"
```

For replay independent of the original scratch paths, start with a private copy of the core's built `lib` tree from the source replay, or copy its `joint/frozen` directory. Extract this supplement's source archive into that copy. The two overlapping source files, `UniformBoundary/Carrier.v` and `UniformLogic/CarrierTest.v`, have identical core hashes. The example runs each supplemental source and the independent probe on the pinned switch. The raw discovery, kernel, assumption commands, outputs and predecessor digests are retained in the evidence archive. [Core source replay](../README.md) · [Supplement commands](evidence.tar.gz)

```sh
tar -xzf "$e/sources.tar.gz" -C "$lib"
python3 - "$lib" <<'PY'
from pathlib import Path
import subprocess, sys
lib = Path(sys.argv[1]).resolve()
maps = [arg for path in sorted(lib.iterdir()) if path.is_dir()
        for arg in ("-Q", str(path), path.name)]
units = ["UniformBoundary.Carrier", "UniformBoundary.Henkin", "UniformLogic.CarrierTest",
         "UniformLogic.StandardCapacity", "UniformEmpty.Carrier", "UniformEmpty.Presentation",
         "UniformEmpty.Deduction", "UniformEmpty.Endpoint", "StepThreeAudit.Additions"]
for name in units:
    ns, unit = name.rsplit(".", 1)
    subprocess.run(["rocq", "compile", "-q", *maps, str(lib / ns / (unit + ".v"))], check=True)
roots = [*units, "Corelib.ssr.ssrunder", "Stdlib.Arith.PeanoNat"]
subprocess.run(["rocq", "check", "-o", "-bytecode-compiler", "yes", *maps,
                *[arg for name in roots for arg in ("-norec", name)]], check=True)
PY
```
