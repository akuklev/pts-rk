# Replay the direct consistency witness

The checked input is the complete 1,930-byte [witness.bin](witness.bin). Its first 915 bytes are the annotated [subject](t.bin) and its last 1,015 bytes are the [claimed classifier](K.bin). The SHA-256 of their concatenation is `90f016ab84b0bad725d3a4492552de6777fc97bc670663c70e0e1fc7f14cf6ef`. [Theorem and interpretation](../../../../theories/self_consistency/direct_witness/window/README.md) · [Machine-readable receipt](receipt.json)

Run the following from the repository root with Node and WABT installed. The last argument is the expected verdict. The process exits successfully only if the stock Wasm module returns that verdict.

```sh
wat2wasm normsubst-typechecker/archive/base255/typechecker.wat -o /tmp/pts-rk-direct-checker.wasm
node docs/direct-r-handoff/verification/direct-binary/check.mjs \
  /tmp/pts-rk-direct-checker.wasm \
  docs/direct-r-handoff/verification/direct-window/witness.bin 1
```

To reproduce the timing in the manuscript, run the following command after assembling the module. It times the exported `check()` once per fresh instance with the certificate already in memory, checks each verdict, and prints the median of 101 runs following 20 warm-up runs.

```sh
node docs/direct-r-handoff/verification/direct-window/time-check.mjs \
  /tmp/pts-rk-direct-checker.wasm \
  docs/direct-r-handoff/verification/direct-window/witness.bin
```

For the Rocq verification, use the toolchain pinned in `docs/DirectR-CI.md`. The current evidence uses a registered development build and a pristine 150-library baseline built during this run. Omitting `--pristine-from` builds a new baseline. The verifier reads the two inherited archives, checks their hashes and verifies the closure of the final modules, including every dependency whose bytes have changed. A separate public-reader closure excludes the closed EA proof and its concrete PTS application.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh \
  theories/self_consistency/direct_witness/window/source/{Source,Witness,Export}.vo \
  theories/self_consistency/direct_witness/window/{Example,Projection,Size}.vo \
  theories/self_consistency/direct_witness/window/pass/Pass.vo
python3 docs/direct-r-handoff/verification/direct-window/verify.py \
  _build/nov30-source-pass-scope/build/default --wat2wasm wat2wasm
```

[Inspect.v](Inspect.v) ascribes the original typing judgments, specialization at every pair, public reader and accepting identity control. [Wire.v](Wire.v) extracts the complete exported terms from their Rocq definitions. The emitter decodes both files and compares every tag, universe and de Bruijn index with the extracted syntax. The checker receives those bytes. Controls keep the subject identical while changing the query, universe or available premises. The formation check uses the exact classifier bytes supplied to the witness check. [Archived inputs, commands and logs](evidence.tar.gz)

The theorem applies to the original binary checker through the specified finite-diagram interpretation. The Wasm module checks annotated PTS typing. Authenticating the source proof, naming the root and connecting the observed query field to the real checker are responsibilities of the Rocq proof. The sealed receipt covers this dependency closure. [Expanded-proof measurements](profile/README.md)
