# From a PTS EA derivation to an Hw proof number

`Bridge.Step2Certificate.step2_certificate classic d` builds a `Checked` witness at the literal `ea_double_superexp_translation encoded_C`. Its field contains chronological Hilbert lines accepted by the original Hw EA checker. `step2_code_checked` verifies the original numerical checker on the canonical packet containing those same lines. The only project-specific proof input is the empty-context Step 2 deduction. The explicit metatheoretic principle is `forall P : Prop, ~~P -> P`. [Theorem](../cut-bridge/Step2Certificate.v) · [How the guards match](../cut-bridge/README.md)

Linux l2hab checked both declarations recursively in a fresh Rocq 9.2 build. All 445 libraries were checked. The kernel context matches the pristine check in the guard acceptance, including inherited dependent functional extensionality. The archive records both timestamps, static source and object hashes, compiler output, tool version, and compressed kernel log. The earlier isolated adapter runs built the 20 unmodified Hw sources pinned by the adapter driver, reported seven closed declarations, and each recursively checked 312 libraries. [Linux numeric certificate receipt](step2-certificate-linux.json) · [Certificate build and kernel logs](step2-certificate-linux.tar.gz) · [Linux adapter and example logs](linux.tar.gz) · [Mac adapter logs](mac.tar.gz)

Run the guard replay **without** `--guard-only` to include both certificate declarations. The accepted input archive and source projection are described in the parent evidence index.

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/cut-bridge/replay.py _build/hw-nov30/fresh-ea-source
```

Both hosts produced byte-identical example formulas, EA proof, H proof, and translated output. The executable translator consumed an explicit H candidate; the checker also rejected the same EA proof when challenged at the single-S source. The positive example is a new 12-line proof on each side. [Example driver](../sample/check.py) · [Output digests](../sample/hashes.json) · [Mac commands and exits](../sample/commands.json)
