# Certified premises, finite execution tests and direct classifier replay

The independent Rocq statements cover construction of a proof-relevant history for every finite program and input, the dependent use of its two composition premises, and specialization of the experimental classifier for every published input pair. They also cover the eleven-rule closure of the finite test, its compilation on generated trees, its specialization to a malformed proof, and two negative typing results for the proposed finite-state interpretation of a bare claim. [Ascriptions](Inspect.v) · [Proof guide](../../../../theories/self_consistency/direct_witness/premise/README.md)

The complete Bottom-query classifier is the subject of `bottom.bin`. The classifier field of that file is the universe at rank nine. The wire cases also exercise the original positive query, the installed application reader, the six-state automaton and the two different universe claims on its guarded predicate. An archived typechecking input consists of the subject followed by its proposed type. The OCaml emitter reads both terms back and compares them with the Rocq-extracted syntax before handing the input to the stock normalizing-substitution Wasm checker. [Samples](Replay.v) · [Per-input results](receipt.json)

Run the following commands at the repository root with the pinned Rocq environment, Node and WABT.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/premise/{Composition,Visit,Gate,Small}.vo
python3 docs/direct-r-handoff/verification/direct-premise/verify.py _build/nov30-source-pass-scope/build/default/theories
```

By default the verifier runs the pristine comparison from scratch. This acceptance run supplied the freshly built pristine baseline with `--pristine-from _build/direct-premise/upstream` and selected WABT with `--wat2wasm /private/tmp/ptsrk-normsubst-walk.TyxdTx/package/bin/wat2wasm`. The evidence includes registered source hashes, fresh assumption reports, exact kernel coverage and commands, the extracted checker inputs and their verdicts. Inherited objects are checked by digest against the preceding accepted closure and the pristine baseline. The finite-table construction for an arbitrary program is proved in Rocq. Its serialized example uses six states. [Verifier](verify.py) · [Archive](evidence.tar.gz)

The receipt records 40 closed reports across eleven source units, nine closed independent ascriptions, 16 directly kernel-checked libraries and 405 matching inherited objects. The complete classifier occupies 15,801,123 bytes before the three-byte universe type. To recover the exact input accepted at rank nine, run

```sh
tar -xOf docs/direct-r-handoff/verification/direct-premise/evidence.tar.gz bottom.bin > /tmp/pts-rk-direct-premise-classifier.bin
```

