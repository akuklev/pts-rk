# Open word admission and the repaired direct classifier

The [independent statements](Inspect.v) pin the inhabitance of the old eight premises with a misparsed source, an original PTS refutation of universal nonemptiness at the positive query, the repaired correspondence on arbitrary finite words, every-standard-pair specialization, and application at Bottom. They also check the open evaluation reader, its computation on two symbolic composition premises and the rank boundary for giving its result to a structural cursor. [Definitions and proofs](../../../../theories/self_consistency/direct_witness/word/) · [Machine-readable receipt](receipt.json)

The [archive](evidence.tar.gz) contains all nine stock-Wasm inputs, the original Rocq sources, independent statements, assumption and kernel logs, executable probes, command records, coverage and pristine evidence. The file `bottom.bin` contains the repaired classifier followed by its three-byte universe type. To extract it from the repository root, run

```sh
tar -xOf docs/direct-r-handoff/verification/direct-word/evidence.tar.gz bottom.bin > /tmp/pts-rk-direct-word.bin
```

The concrete VM tests exhaust all 65 binary trees with up to five forks, compare 65 anomalous singleton spellings, and recover the original 66,961-bit application specimen using the repaired parser. These finite tests accompany the all-word Rocq theorems. The gigantic arithmetic observation for the positive original application is constructed symbolically in Rocq. The executable rank and presence checks use the smaller terms listed in the [wire generator](Replay.v).

With the pinned toolchain, Node and WABT available, the focused build and separate verification run from the repository root as follows.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/word/{Trace,Presence,Fixed,Admission}.vo
python3 docs/direct-r-handoff/verification/direct-word/verify.py _build/nov30-source-pass-scope/build/default/theories
```

The verifier creates a fresh work directory and a pristine baseline. The acceptance run supplied its own separately built baseline with `--pristine-from _build/direct-word/upstream` and selected WABT with `--wat2wasm /private/tmp/ptsrk-normsubst-walk.TyxdTx/package/bin/wat2wasm`. Each wire record gives the number of subject and classifier bytes, verdict, input hash, check time and linear memory after the call. The direct inhabitant remains open.
