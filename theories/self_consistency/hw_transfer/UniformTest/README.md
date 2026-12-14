# Branch-selected Hw deduction tests

`Selected.numeral_term n` returns a closed annotated PTS term and its original `typ` derivation at `sentence_translation (Selected.classifier (Ex (Theories.numeral n)))` for every standard `n`. The classifier uses the closed `Selector.finite_branch` and `UniformLogic.Branch.mix` on domains and atomic formulas. The guard stays inside the R sentence throughout. [Selected.v](Selected.v)

Both branches use strict R order for membership. Their domains start at zero and one, respectively. Their witnesses for the same Hw ordinal are the R numerals for `n` and `S n`. The derivation uses the finite case axiom R4 to prove the literal Hw successor membership formula for every quantified element. The two witnesses work in arbitrary R assumption contexts and at arbitrary de Bruijn depths. [Order.v](Order.v) · [Ordinal.v](Ordinal.v)

| Source test | Checked conclusion |
|---|---|
| The `HNumeral n` line in `THFinite` | `Selected.replay_numeral` replays the line in R at one fixed scheme. `Selected.distinguishes_every_level k` pairs the positive deduction for the next numeral with an R refutation at fixed finite level `k`. |
| Base-H separation by the predicate `z ≠ z`, followed by generalization | The two proof lines and their numerical packet check. `Selected.separation_term` has the literal mixed classifier of their conclusion. The object proof produces an empty subset in each domain. [Separation.v](Separation.v) |
| The empty ordinal in base H | `Admission.zero_in_H` derives its literal existence from separation in the original Hilbert theory. `Endpoint.empty_ordinal` interprets that proof using two complete finite H models under an arbitrary closed R switch. [Admission.v](Admission.v) · [Endpoint.v](Endpoint.v) |
| A fixed finite level on the positive branch | Past that level, the existence translation implies the negation of the switch in R, for *any* other branch. For the two adjacent levels, the mixed translation of the first missed numeral is provably equivalent to that negation. [Threshold.v](Threshold.v) |
| Base-H hierarchy with `b = V(a)`, followed by generalization | The ordinal test assigns the first code to `V(a)`. R refutes the mixed translation of these accepted H lines. `Hierarchy.no_transport` rules out full H deduction preservation for these particular schemes. The complete finite-model and Henkin branch interpretations are separate obligations. [Hierarchy.v](Hierarchy.v) |

## Private replay

From the repository root, with the restored Hw sources and accepted `combined-fixed-0` objects available, run the following command using a fresh output directory.

```sh
python3 theories/self_consistency/hw_transfer/UniformTest/replay.py \
  _build/step3-uniform-test/replay-01
```

The driver verifies pinned source and cached input hashes, compiles in one job, recursively checks the new modules and their dependencies, and compares the assumption summary to the accepted fixed-level baseline. The output contains `result.json`, per-stage commands and exits, compiler logs, and the kernel log. [Input pins](pins.json) · [Replay](replay.py)

The fresh replay on the final selector template (SHA-256 `f17f5e067f93fdadfdb9eaafe0e436e5ae97b424ac0708ddd0e69a20ba6ed4c6`) compiled 17 modules. Rocq 9.2 checked 304 libraries recursively, all 28 test assumption reports closed, and the final context matched the pristine PTS baseline byte for byte. [Receipt](receipt.json) · [Final-selector logs](../../../../docs/direct-r-handoff/verification/step3-uniform-test/final-f17f5e06/README.md) · [Earlier selector replay](../../../../docs/direct-r-handoff/verification/step3-uniform-test/historic-345a24d5/README.md)
