# The PTS checker sentence in each externally chosen finite diagram

`step2_at_finite_level` composes the native Hw transfer at the project checker sentence, the finite H model, the fixed-level Robinson-R deduction compiler, and the existing functional interpretation of R in original PTSrk. It takes the literal project Step 2 EA deduction, explicit metatheoretic double-negation elimination, an externally chosen natural number `m`, and a valuation in `V_(m+1)`. It supplies a dependent pair containing an annotated closed PTS term and an original typing derivation at

```coq
DirectRFirstOrder.FirstOrder.sentence_translation
  (ModelDiagram.sentence m rho (full_nat_translation 0 encoded_C))
```

The source H sentence is closed. The finite diagram API also accepts open formulas and therefore takes the valuation explicitly. Its R classifying formula depends on the chosen finite level. At level `m` the original H numeral-existence axiom for `m+1` already fails. The manuscript's `J` requires one internally defined interpretation covering every numeral axiom and both Visser branches. Proving that interpretation and its comparison down to the specified PTS classifier remains open. The Step 2 EA deduction is also still open. [Composed theorem](AtFiniteLevel.v) · [Exact numeral boundary](../finite-presentation/LevelBoundary.v) · [Fixed-level compiler](../robinson-fragments/CHECKS.md)

The native and finite acceptance runs each supply a pinned source projection. The replay checks their source digests, requires byte identity wherever their module names overlap, builds their union from source in a fresh Dune directory and checks the combined theorem's transitive assumptions. Recreate the two projections with the corresponding replay drivers before running the following from the repository root.

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/fixed-level-pts/replay.py \
  _build/hw-nov30/native-transfer/fresh-project-sources \
  /private/tmp/r-pts.0zTXf4/acceptance \
  _build/hw-nov30/fresh-concrete-finite-result
```

The fresh combined build passed on Rocq 9.2. The named assumption report is closed. Recursive kernel checking covered 623 libraries and matched the pristine PTS kernel context. [Receipt](result.json) · [Commands, versions and logs](evidence.tar.gz)
