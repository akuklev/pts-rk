# Native EA-to-H transfer for the PTS checker formula

`NativeTransfer.PTSTransfer.transfer_step2` passes a project Step 2 deduction through `Bridge.Step2Certificate.step2_certificate` and the actual Hw zero-margin translator. Its mathematical inputs are double-negation elimination for propositions and a derivation `ElementaryArithmetic.derives [] ArithmeticCutCheckerTrace.consistency`. For every candidate list, including the empty list, it proves that the translator returns an output at margin zero. Both native H checks accept that output at exactly `full_nat_translation 0 encoded_C`. The first check consumes its Hilbert proof and the second consumes its numerical packet code. Producing the project-specific packet requires the Step 2 deduction. [Project root](PTSTransfer.v) · [Eight kernel-printed types and assumption reports](theorem-types.log)

The native theorem used by the translator retains its archived statement.

```coq
Theorem ea_h_double_superexp_conservation (classic : h_classical) phi :
  pi1_pred_sentenceb phi = true ->
  Provable TEA (ea_double_superexp_translation phi) ->
  Provable TH (full_nat_translation 0 phi).
```

The compiled `CertifiedForwardTranslation.v`, `ForwardTranslationTests.v`, `Step2Certificate.v` and supplied `PTSTransfer.v` are byte-identical to their respective inputs. The native successor-nonzero example has an actual 764-line 2S EA certificate and a 226-line H certificate. The build checks the latter at the full-NAT translation and checks the native translator returning at margin zero on the former. The general translator tries candidates and falls back on exhaustive decidable proof search. It takes classical logic explicitly and requires no separate choice argument. [Root hashes and claims](receipt.json) · [Theorem types](theorem-types.log)

## Source port and acceptance

The local macOS arm64 run used Rocq core 9.2.0, Stdlib 9.1.0, OCaml 4.14.2 and Dune 3.23.1. The restored workspace contains a 9.0.1 conservation object. Its digest is in the receipt. This acceptance rebuilt from source with 9.2, separately from the archived Hw release.

The unmodified 9.2 attempt reached a generalized-rewriting assertion at `HSetSemantics.v:405`. Opening the binders fixed the functional-graph and addition-recursion denotation proofs in that file. Other affected proofs rewrite through explicit applications of the standard universal quantifier and implication. The patch changes 22 proof bodies in 14 Hw modules. Replay compares each altered file outside its proof bodies, including every proof terminator, against its archive-index-verified source. All 44 vendored sources match the index byte for byte. An external module supplies the two legacy `FinFun` notation names during compilation of the Undecidability library. [Tactic patch](proof-tactics.patch) · [Stdlib name compatibility](Names.v) · [Per-module original and compiled digests](receipt.json)

The combined build compiled all 350 staged modules, including 195 Hw modules. Recursive `rocq check` checked all 350 among 561 libraries. Each of the eight individual `Print Assumptions` reports is closed. The loaded-library context contains `functional_extensionality_dep` and matches a fresh check of pristine `PTSrk.Ranks` at `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. Both context reports record predicative Set and empty inventories for type-in-type, unsafe (co)fixpoints and assumed positivity. [Receipt](receipt.json) · [Build and kernel evidence](evidence.tar.gz)

## Reproduction

With the restored archive at `_build/hw-nov30/work`, its indexed ZIP at `_build/hw-nov30/hw.zip`, and the project switch active, run the following from the repository root. The destination must be new. The script stages the project, Bridge, native and vendor sources, disables the Dune cache, runs the compiler and independent kernel checker, and builds the pristine comparator. [Source replay](replay.py)

```sh
receipt=docs/direct-r-handoff/verification/hw-transfer-2026-11-30/native-transfer
python3 -B "$receipt/replay.py" _build/hw-nov30/native-transfer/rebuilt -j 6
```

For a worker with the staged `fresh-2` tree and an active Rocq 9.2 project switch, copy `check-staged.py`, `receipt.json` and `staged.sha256` together. Supply a new destination. The runner copies only the 362 manifest-listed files, verifies each SHA-256, builds all three roots, reprints the eight reports, checks all staged modules recursively and compares the context with the receipt's pristine context. Compiler objects and caches from the staging host are excluded. It records the worker's commands, exits and logs in the new directory. A second clean macOS run of this portable path also checked 350 staged modules across 561 libraries. [Portable runner](check-staged.py) · [Staged source manifest](staged.sha256)

```sh
python3 -B check-staged.py /path/to/fresh-2 /path/to/fresh-worker-run -j 6
```

The independent Linux l2hab run rebuilt all 350 staged source modules, obtained all eight closed reports, and recursively checked 561 libraries. Its kernel context matches the pristine context. The first Linux run omitted the compatibility prebuild and failed to locate `NTCompat.Names`. The canonical staged replay includes this dependency and passed on a fresh build. [Linux result](linux.json) · [Commands, versions, build and kernel logs](linux-logs.tar.gz)
