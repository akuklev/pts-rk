# Low-carrier obstruction and two symbolic graph refutations

The independent ascriptions spell out the types of both refuters with three universally quantified tree variables. They check the low-carrier collision, instantiate the exact six-state transition table, retain every genuine run, and specialize both readings at the same published inputs. The reverse-map probe checks what would follow from a reverse implication just at the smallest conflicting constant claim. [Inspect.v](Inspect.v) · [Proof guide](../../../../theories/self_consistency/direct_witness/algebra/README.md)

Run the registered build and fresh audit from the repository root with the pinned Rocq environment, Node and WABT.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/algebra/{Published,Raise,Six}.vo
python3 docs/direct-r-handoff/verification/direct-algebra/verify.py _build/nov30-source-pass-scope/build/default/theories
```

The acceptance run used `--pristine-from _build/direct-algebra/upstream` for the newly built pristine baseline and `--wat2wasm /private/tmp/ptsrk-normsubst-walk.TyxdTx/package/bin/wat2wasm`. The archive contains source and object fingerprints, assumption reports, kernel coverage, the extracted syntax used by the emitter, and ten serialized test inputs with their checker results. The constructive programs have a separate dependency check. External normalization and canonicity enter the mathematical obstruction proof. [Verifier](verify.py) · [Receipt](receipt.json) · [Evidence archive](evidence.tar.gz)

The stock checker accepts the 27,149-byte symbolic constant-program refuter and the 4,228,902-byte symbolic sequential refuter. The same 27,251-byte specialized constant-program term is accepted for the conflicting algebra-first claim and rejected at the original graph premise. It is also rejected against the true empty-output premise. Positive execution proofs for both programs are accepted. Each wire input contains the full annotated subject followed by its proposed classifier. [Samples](Replay.v) · [Wire sizes and verdicts](receipt.json)
