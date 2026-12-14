# Complete binary classifier and dependent second use

The file `full-bottom.bin` contains the complete annotated classifier followed by its three-byte universe type. The stock normalizing-substitution Wasm module checks both directly. To extract the original input from the [evidence archive](evidence.tar.gz), run

```sh
tar -xOf docs/direct-r-handoff/verification/direct-binary/evidence.tar.gz full-bottom.bin > /tmp/pts-rk-direct-bottom.bin
```

The [receipt](receipt.json) gives the individual term sizes, input hashes, Wasm results, elapsed check times and linear-memory sizes after checking. The two rejection cases change the claimed universe and the classifier of the dependent second use. The staged reader output and an independently constructed expected output have distinct serialized inputs and identical normal forms. Another well-typed output gives a different normal form. [Emitted cases](Replay.v) · [Stock checker harness](check.mjs)

The [independent Rocq ascriptions](Inspect.v) pin the pointwise published query, binary parser, dependent second application, every-input specialization and positive proof-trace family. The [extracted diagnostic](measure.ml) also compares the decoded tree to the original source and checks both the source and the returned certificates. The positive observation for the identity has a separately proved unary size bound. The archive contains the full classifier and the source-specific operational checks. The eventual closed inhabitant of the classifier remains an open proof obligation. [Proof guide](../../../../theories/self_consistency/direct_witness/binary/README.md)

From the repository root, with the pinned Rocq environment, Node and WABT available, run

```sh
bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/binary/{Boundary,Control}.vo
python3 docs/direct-r-handoff/verification/direct-binary/verify.py _build/nov30-source-pass-scope/build/default/theories
```

Use the registered build directory printed by the first command if it differs on your machine. The verifier builds a fresh 150-library pristine baseline by default. This run supplied its own freshly built baseline with `--pristine-from _build/direct-binary/upstream` and selected WABT with `--wat2wasm /private/tmp/ptsrk-normsubst-walk.TyxdTx/package/bin/wat2wasm`. The archive records the concrete commands, tool locations, timing, exits, source snapshots, dependency hashes and all ten wire inputs.
