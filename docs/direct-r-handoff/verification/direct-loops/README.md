# Accumulator recursion and the published proof query

The independent ascriptions spell out the two recursive refuters on arbitrary trees, the collision for the published positive proof query, exactness for every standard proof number at a supplied bound, and the original PTS application of the conditional Bottom attacker. Two concrete assignments check that neither child of the successor clause suffices for the invariant. [Ascriptions](Inspect.v) · [Proof guide](../../../../theories/self_consistency/direct_witness/loops/README.md)

From the repository root, use the pinned Rocq environment, Node and WABT.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/loops/{Accumulator,Collision,Target,Slice,Controls}.vo
python3 docs/direct-r-handoff/verification/direct-loops/verify.py _build/nov30-source-pass-scope/build/default/theories
```

The acceptance run uses the fresh 150-library baseline from `--pristine-from _build/direct-loops/upstream` and the assembler at `--wat2wasm /private/tmp/ptsrk-normsubst-walk.TyxdTx/package/bin/wat2wasm`. The archive contains the full annotated wire inputs, negative controls, compiler and checker logs, per-stage exit codes, hashes and assumption reports. The constructive programs have a separate dependency check. [Verifier](verify.py) · [Wire cases](Replay.v) · [Receipt](receipt.json) · [Evidence archive](evidence.tar.gz)
