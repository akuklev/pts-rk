# Direct subtraction proof checks

The independent statements spell out the original subtraction program, both directions on actual inputs, the arbitrary-initial-state threshold law, the rank-four field certificate, and the rank-seven parent for the two real operand evaluations. The symbolic parent control uses Nil and identity at separate program positions. [Probes](Inspect.v) · [Proof guide](../../../../theories/self_consistency/direct_witness/subtraction/README.md)

From the repository root in the pinned Rocq environment, with Node and WABT available, run

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/subtraction/{Step,Folds,Refute,Macro,Joined}.vo
python3 docs/direct-r-handoff/verification/direct-subtraction/verify.py _build/nov30-source-pass-scope/build/default/theories
```

The verifier checks the new registered objects with the kernel and compares the assumption context with a fresh upstream build. It accounts for every loaded library by direct replay or a previously accepted hash. The stock normalizing-substitution Wasm checker receives the extracted annotated subject and classifier for each control. These include above-bound, equal-bound, below-bound, nonnumeric, and zero-fuel inputs, correct and incorrect claims for a genuine proof, root refuters applied to matching results, and two deliberate rank changes. [Emitter inputs](Replay.v) · [Reproducer](verify.py) · [Receipt](receipt.json)
