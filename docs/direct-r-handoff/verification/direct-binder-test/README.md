# Direct hereditary substitution under a changed binder

The source proof applies a lambda to a checked replacement for `P : ΠX:U₀.U₀`. Its body returns `λk. k (P Uⱼ)` where the annotation on `k` is `Π_:U₀.P Uⱼ`. Replacing `P` exposes a redex in the annotation, the argument and the result classifier. The replacement permits arbitrary universe indices and arbitrarily nested redexes from the grammar in Expressions.v. [Source family](../../../../theories/self_consistency/direct_witness/binder/Expressions.v)

The literal PTS program consumes generators for three scoped fields of the decoded original proof. Each generator is indexed by the result of reading that physical address. The continuation receives the original domain, both grades, the operand annotation, and the recomputed subject and classifier. The next consumer builds the original syntax for `g fresh` at the dependent classifier `old k`. The joint ascription checks the decoded number, the typing of the internal program's result as a syntax code, its β-computation and the original typing of the decoded second application. The original signed path includes a detour through an untypable term. [Ascription](Inspect.v) · [Second use](../../../../theories/self_consistency/direct_witness/binder/Second.v) · [Original typing and signed equality](../../../../theories/self_consistency/direct_witness/binder/Reuse.v)

Two negative tests delimit this result. The numerical graph accepts motives returning U₁. Uniqueness of original PTS typing excludes the particular U₄ application evidence at that rank. A reflexive conversion around the source operator preserves acceptance at the published ordinary proof query while making the specialized lambda reader return `None`. Rocq separately recovers both hereditary computations at any actual application in an accepted proof. That general theorem runs in the metatheory. [Uniform source theorem](../../../../theories/self_consistency/direct_witness/binder/Source.v) · [Rank proof](../../../../theories/self_consistency/direct_witness/binder/Boundary.v) · [Proof-shape control](../../../../theories/self_consistency/direct_witness/binder/Control.v)

## Independent replay

The eighteen tests use the stock normalizing-substitution Wasm module. Two controls supply deliberately invalid classifiers. Five pairs of distinct wire inputs also compare their complete output bytes after normalization. For the concrete test, the original universe parameter is 3 and the nested replacement returns universe 8. The closed second application occupies 360 bytes with its old classifier. Reading the source addresses before export gives a 1,585,844-byte program-and-classifier pair. Wasm evaluates the unreduced hereditary traversals on these fields and returns the same output as an independent encoding of `g fresh` and `old k`. The extraction takes the selected fields from the actual original derivation. [Replay cases](Replay.v) · [Source specialization theorem](../../../../theories/self_consistency/direct_witness/binder/Second.v)

The full unspecialized second-use subject measures 1,309,879,296 bytes, plus 32 bytes for its classifier. The size calculation walks the extracted original AST using the wire format's constructor lengths. Rocq checks its typing and β-equivalence to the specialized program. The Wasm replay uses the specialized input and separately checks the unspecialized program itself at its dependent function type. [Size calculation](measure.ml) · [Wire format and checker](../../../../normsubst-typechecker/README.md)

## Reproduction

Use the pinned Rocq switch, Node and WABT. The incremental driver prints its Dune path. Supply the corresponding absolute `default/theories` directory to the verifier. By default the verifier performs a fresh 150-library pristine run. Its optional `--pristine-from` argument accepts the separate pristine stage from the same run.

```sh
bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/binder/{Second,Control,Boundary,Worker}.vo
python3 -B docs/direct-r-handoff/verification/direct-binder-test/verify.py "$PWD/_build/rocq-dev/default/theories" --wat2wasm wat2wasm
```

The verifier matches working sources to registered sources, prints fresh assumption reports, kernel-checks the registered modules and any dependencies lacking a previously accepted hash, and compares the complete context to pristine. It then compiles the independent ascriptions, extracts the examples, assembles the checked-in WAT, replays the wire pairs and reads back the evidence archive. [Verifier](verify.py) · [Receipt](receipt.json) · [Sources, runs and wire images](evidence.tar.gz)
