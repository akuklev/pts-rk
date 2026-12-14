# Finite H diagrams in functional Robinson R

For every externally fixed level $m$, every native Hw formula $p$, and every valuation in the checked model $V_{m+1}$, `fixed_level_diagram` gives two implications. Satisfaction yields an empty-context deduction of the compiled R sentence. Failure of satisfaction yields an empty-context deduction of its R negation. Both conclusions use the project's original `Interpretation_of_R.functional.DirectRFunctionalSyntax.FunctionalSyntax.derives`. The underlying `diagram_report` works at arbitrary R variable arity and in arbitrary assumption contexts. [Diagram theorem](ModelDiagram.v) · [Externally enumerated model](../finite-models/CHECKS.md)

## Object-language construction

The carrier consists of the codes $0,\ldots,T_{m+1}-1$, with $T_0=0$ and $T_{k+1}=2^{T_k}$. Variables dispatch on a finite disjunction of R numeral equalities. The unary hierarchy operation uses the model's `level` function, membership uses the finite bit table, and equality compares the resulting numerals in R. The remaining native symbols use their specified default or false interpretations. Implication and negation translate recursively. Every H universal produces an actual R universal with the guard $x\le\overline{T_{m+1}-1}$. The translation accepts open R term environments, and `compile_subst` proves that R substitution commutes with it, including below a binder. The endpoint `sentence` supplies a numeral name for each free H variable. [Compiler and substitution proof](ModelDiagram.v)

`list_cases` eliminates the original flat negative disjunction over any finite list of numeral indices, including the empty list and lists with repetitions. `bound_instance` uses R4 and equality replacement to derive $A(t)$ from $t\le\bar b$ and deductions of $A(\bar i)$ for every standard $i\le b$. To refute a bounded universal, the diagram proof chooses a counterexample from the external enumeration, instantiates the R universal at its numeral, and proves the guard. `numeral_order` supplies that guard using R5, R4 and R3. This uses the one-way functional R4 axiom exactly as declared. [Finite folds and ground order](FiniteFold.v)

`fragment_deductions` gives the R deductions for every accepted axiom on a finite tag list, at the common level given by the maximum numeral tag height. `theorem_deductions` gives, for each native THFinite theorem, a threshold above which every fixed-level translation at every valuation has an R deduction. Both thresholds are external. The remaining Visser finite-branch obligation is to define a single internal interpretation in R that selects and represents the fragment and its model, then prove its branch conditions and translated axioms there. An arithmetized generator of proof numbers would require a further coding theorem for these source deductions in `Prop`. [Fragment and theorem corollaries](ModelDiagram.v)

## Verification and integration

The fresh Rocq 9.2.0 build closed all 11 marked assumption reports. Recursive checking covered 228 libraries for the audit, 225 for the unmodified source-deduction and finite-model roots together, and 150 for pristine PTSrk Ranks. All three complete context summaries agree byte for byte. Their sole listed axiom is the upstream dependent functional extensionality declaration. The 12 PTSrk sources matched the pristine Git blobs at `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. The four native Hw sources matched the joined zip manifest. The archive includes the input manifest and sources, build and kernel logs, exact command vectors, timestamps, exit codes, and earlier incremental diagnostics. [Receipt](result.json) · [Acceptance archive](acceptance.tar.gz)

The verified object is `/private/tmp/r-fragments.PNivyr/acceptance/build/default/Robinson/ModelDiagram.vo`. The isolated logical import is `From Robinson Require Import ModelDiagram.` For project integration, register the two modules under the chosen library and provide the functional R, Hw, and AppendixA dependencies used in the archived scratch Dune stanzas. All changes for this obligation live in this directory.

From the repository root, use a fresh scratch path for the first command and pass the same path to the second.

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/robinson-fragments/replay.py /private/tmp/robinson-finite-fresh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/robinson-fragments/pristine.py /private/tmp/robinson-finite-fresh
```

## Original PTS witnesses

Given an accepted base-H packet, `base_packet_witness` returns a closed annotated term with its original typing derivation at **every externally supplied level** $m$ and valuation $\rho$. Write `A = ModelDiagram.sentence m rho (packet_target packet)`. The result has the exact sigma type below. `base_code_witness` takes Hw's numerical `check_code_for TH p c = true` verdict. Both use native checker soundness, satisfaction in `FiniteModel.base_model m`, the positive R diagram proof and the accepted `DirectRTheorem7.Theorem7.effective_deduction`. [Witnesses](FinitePTS.v)

```coq
{ t : Term nat 0 |
  @typ nat RankSorts 0 ε t (DirectRFirstOrder.FirstOrder.sentence_translation A) }
```

`truth_witness` and `refutation_witness` take positive and negative satisfaction evidence for an arbitrary Hw formula. The latter uses `sentence_translation (FunctionalSyntax.neg A)`. For THFinite, `accepted_axiom_witness` takes any level at least as large as the numeral tag height, and `finite_packet_witness` uses the maximum tag height on the checked proof's lines. The level determines the finite tables and the numeral bound before Theorem 7 is applied. The manuscript's uniform $J$ needs an internal interpretation and a comparison at the literal target `J(NAT(C))`. The present witnesses have the fixed-level type displayed above. [Finite-level source](FinitePTS.v)

The combined fresh build closed 18 marked assumption reports, including all seven PTS witnesses. Recursive checking covered 287 libraries for the endpoint audit, 283 for the input roots including Theorem 7, and 150 for pristine Ranks. All three complete context summaries match. The two diagram source hashes match the earlier finite-level receipt. The combined staged Dune project lives at `/private/tmp/r-pts.0zTXf4/acceptance/src`. Its endpoint object is `/private/tmp/r-pts.0zTXf4/acceptance/build/default/Robinson/FinitePTS.vo`. Integration requires registering `FinitePTS` alongside the two Robinson modules and including `Fragments.CodedFragments`, `Hw.ProofCode`, and the functional Theorem 7 library. [Final receipt](pts-result.json) · [Combined sources, replay drivers and raw checks](pts-acceptance.tar.gz)

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/robinson-fragments/replay.py --pts /private/tmp/finite-pts-fresh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/robinson-fragments/pristine.py /private/tmp/finite-pts-fresh
```
