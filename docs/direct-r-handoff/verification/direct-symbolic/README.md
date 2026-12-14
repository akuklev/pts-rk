# Verification of the symbolic-bound and address experiment

The independent probes check the two numerical inputs, original PTS typing of the positive-row reader, computation in arbitrary observation algebras, the rank obstruction, and a typed refuter for every unequal pair of ground trees. The subtraction probe uses the literal program and checks the routed term against its actual output. [Independent declarations](Inspect.v) · [Proof guide](../../../../theories/self_consistency/direct_witness/symbolic/README.md)

From the repository root with the pinned Rocq environment, Node and WABT available, run

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/symbolic/{Ports,Counted,Original}.vo
python3 docs/direct-r-handoff/verification/direct-symbolic/verify.py _build/nov30-source-pass-scope/build/default/theories
```

The verifier creates a pristine baseline or accepts a fresh one through `--pristine-from`. It checks every new object with Rocq, accounts for transitive dependencies by kernel replay or a previously accepted hash, and runs the normalizing-substitution Wasm checker on extracted annotated terms. The counterexamples change the claimed rank, reverse a numerical comparison, or present the same refuter with two identical trees. [Wire inputs](Replay.v) · [Reproducer](verify.py) · [Receipt](receipt.json)
