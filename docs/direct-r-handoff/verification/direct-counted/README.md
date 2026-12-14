# Marked checker and signed transport verification

Use the pinned Rocq environment, Node and WABT from the repository root.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/counted/{Physical,Observe,Transport,Diagonal,Checker}.vo
python3 docs/direct-r-handoff/verification/direct-counted/verify.py _build/nov30-source-pass-scope/build/default/theories
```

The verifier checks the registered source and objects, compares the kernel context with a fresh upstream build, and records the verification of every loaded object. Independent statements pin the original program, numerical comparison, predicate, binder change, signed replay and two dependent uses. The stock normalizing-substitution Wasm module checks the emitted subject and classifier for each case. Paired negative controls reuse byte-identical subjects. [Independent statements](Inspect.v) · [Wasm cases](Replay.v) · [Receipt](receipt.json)
