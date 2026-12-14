# Proof-line replay on the actual zero-margin H target

Let `P = full_nat_translation 0 HWFormulaC.encoded_C`. The converted caller table selects `P` at positive ID **305756** in theory `TH`. Shared replay accepted a five-line derivation of `P → P`. With the same formula bindings and identical certificate bytes, selecting `P` as the caller's target gave **REJECT**. Replacing the final MP claim with `P` also gave **REJECT**, this time at the rule check. The H derivation of `P` itself remains open. [Caller target](NAT0.target.gz) · [Five proof lines](identity.lines) · [Acceptance receipt](receipt.json)

## Target identity and language

The converter reads the pinned `NAT0.dag.gz` in topological order, checks its gzip and decompressed SHA-256, and emits the existing `target1` format. The native table has 150 variable rows and 305,606 formula rows. Variables become ordinary Hw terms at the atomic leaves. Formula row `i` gets positive ID `i+1`; compound nodes refer to their children by ID. This loader covers the actual NAT0 vocabulary of variables, equality, binary relations, implication, negation and universal quantification. [Converter](convert.py) · [Native target and translation provenance](../../sharing/translated/README.md)

After the extracted `FormulaTable.build TH`, the inspector looked up every formula entry. For compound entries it checked that the stored tree points to the children named by its shape. It read the variables and relation symbol back from atomic entries. All 305,606 formula rows agreed individually with their native rows, and a fresh bottom-up hash on the **arena readback** gave the published structural root `adc6c4a531c142d67b0487b7dcba645ab14b0a86a39c044cf36c6d4d915e61df`. The root's language bit was true. `built_root_language` identifies this bit with Hw's original `Theories.formula_wf TH` on the root and identifies its tree with `target_value`. Both checks operate on shared data. [Readback](check.ml) · [Structural comparison](audit_readback.py) · [Language theorem](RootLanguage.v)

The converted target occupies 7,064,268 bytes as plain `target1` and 1,788,904 bytes as gzip. Its plain-file SHA-256 is `64941a0f10a25d1d27d35bce9cd7622653792543de8c083730ce2899715848ff`. The receipt also pins the gzip artifact, input files, parent proof objects and extracted source. [Hashes and stage commands](receipt.json)

## Proof checks

The proof follows Hw's `LogicalCertificates.logical_identity`. With `I = P → P`, its lines use S at `(P,I,P)`, K at `(P,I)`, MP on lines 1 and 2, K at `(P,P)`, and MP on lines 3 and 4. The positive and negative stock-CLI fixtures both contain the caller table for `P` plus one row for `I`, with five additional formula nodes in the proof. Only the selected root differs between the two caller files. [Certificate](identity.lines) · [Stage logs](logs.tar.gz)

| Caller target | Submitted proof | Extracted verdict |
|---|---|---|
| `P → P`, ID 305757 | Five identity lines | ACCEPT |
| `P`, ID 305756 | Same prefix bindings, same lines and proof nodes | REJECT |
| `P`, ID 305756 | Final MP claims `P` | REJECT |
| `P`, bare converted table | Same lines, identity node moved into the proof's additional nodes | REJECT |

The original `PinnedReplay.pinned_agreement` supplies the implication from successful shared replay to `Hw.Hilbert.check` on the submitted lines' literal expansion. The additional Rocq lemma concerns the root language query. Both printed assumption reports closed. The recursive kernel check covered 227 libraries and matched the pristine Hw context with zero axioms. The link from the gzip bytes to the formula table was checked by the executable conversion and readback. [Original agreement theorem](../PinnedReplay.v) · [Language theorem](RootLanguage.v) · [Previous checker acceptance](../acceptance.json)

## Replay

One bounded run completed all 13 stages in 46.148 seconds with a 120-second overall limit and a 45-second limit per subprocess. It used Rocq 9.2 and OCaml 4.14.2. The fresh extraction matched the previously accepted checker sources byte for byte. The streaming loader uses the existing binding and proof-line parsers. A second check ran the existing whole-file CLI on both challenge files with its S-expression byte and node budgets set to their measured sizes, 7,064,297 and 1,655,627. [Driver](run.py) · [Stage receipts](receipt.json)

From the repository root, supply a fresh scratch directory and the accepted parent proof-lines build. The driver defaults to `_build/hw-nov30/proof-lines/accept` for the latter.

```sh
files=docs/direct-r-handoff/verification/hw-transfer-2026-11-30/proof-lines/actual-target
work=_build/hw-nov30/proof-lines/actual-target-replay
python3 -B "$files/run.py" "$work"
```

The resulting executable can check a new ordinary `lines1` candidate directly against the bare `P` root. The caller supplies the converted target pinned above.

```sh
"$work/actual-check" check "$work/NAT0.target" candidate.lines
```
