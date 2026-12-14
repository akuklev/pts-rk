# Finite-proof separation and the zero-margin instance

Let `P = full_nat_translation 0 encoded_C`. From the original guarded EA consistency deduction and the explicit metatheoretic double-negation elimination used in the Hw transfer, `RankFragmentTarget.Instance.exact_target` derives a closed arithmetic sentence in Robinson R. Its source is precisely `P`. The real Hilbert and numerical packet checkers accept the certificate used in its translation. `Functional.witness` returns a closed annotated PTS-rk term and its original typing derivation at the project's functional translation of that R sentence. Both constructions use certified searches symbolically. [Source deduction](../step3-proof-specific/Direct.v) · [Instance](../../../../theories/self_consistency/hw_transfer/RankFragmentTarget/Instance.v) · [Original typing](../../../../theories/self_consistency/hw_transfer/RankFragmentTarget/Functional.v)

## What is fixed

For each finite H proof, its actual separation axiom lines supply a finite list of predicates. The list admits arbitrary unbounded quantifiers, arbitrary finite arity and free assignments. R chooses an interpretation for that entire list. Each Hilbert line and each eigenvariable uses the same choice. For a finite collection of proofs, `common_packet` uses their combined list. [Selection](../../../../theories/self_consistency/hw_transfer/RankFragment/Choice.v) · [Quantifiers](../../../../theories/self_consistency/hw_transfer/RankFragment/World.v) · [Axioms and checker recursion](../../../../theories/self_consistency/hw_transfer/RankFragment/Replay.v)

The first collection of arithmetic tests handles evaluation below a rank supplied as an argument. The second handles evaluation over all names in the reference domain. If it covers the reference names, R uses that domain. Otherwise an omitted reference name supplies a ceiling at least as high as the rank of every prescribed standard Ackermann code. A subset stays below its base rank, so its witness stays in the chosen domain. The object theory proves the choice exists. It can specialize or generalize an arbitrary admitted assignment while retaining that choice. [Parameterized truth](../../../../theories/self_consistency/hw_transfer/RankFragment/Maximum.v) · [Bound on the subset](../../../../theories/self_consistency/hw_transfer/RankFragment/Subset.v) · [Capped separation](../../../../theories/self_consistency/hw_transfer/RankFragment/Slice.v)

The published R formula combines the accepted stopped diagram with the continuing interpretations above. The construction establishes finite-proof preservation for base H. A manuscript interpretation of HFinite requires one proof-independent logical translation. Admission of each standard Ackermann code is proved here; realization of the literal full numeral scheme on this family is a distinct statement. The outstanding target comparison concerns the quantifier domains as well as equality and membership. The field-only control checks a formula whose truth changes between adjacent finite ranks at a common parameter, for arbitrarily large ranks. Its scope is that formula and those finite models. [R formula](../../../../theories/self_consistency/hw_transfer/RankFragment/Publication.v) · [Literal checks and finite-rank control](TargetControl.v) · [Roadmap](../../GOAL5-ROADMAP.md#planning-estimates)

## Reproduction

Run these commands from the repository root with the pinned optional Hw environment and the saved zero-margin dependency load path.

```sh
python3 -B docs/direct-r-handoff/verification/step3-rank-fragment/verify.py
python3 -B docs/direct-r-handoff/verification/step3-rank-fragment/verify_target.py
```

The first command compiles the arithmetic development and controls and checks its entire dependency closure directly. The second uses Step 2's larger load path, recompiles the arithmetic client on that fingerprint, and checks the actual conservation deduction, R conclusion, numerical certificate and original typing together. Each verifier starts with an independent pristine run and reads every archived member back. The target verifier checks prior object hashes against the sealed proof-specific and arithmetic archives. [Arithmetic receipt](receipt.json) · [Arithmetic logs and source](evidence.tar.gz) · [Target receipt](target/receipt.json) · [Target logs and source](target/evidence.tar.gz)

The arithmetic run produced 238 closed reports and directly checked 570 libraries. The integration run produced 223 closed reports and covered 5,384 libraries, with 250 checked directly and 5,134 exact inherited object hashes. Both reproduced the pristine assumption context. The account-wide meter moved one displayed weekly point during the run. [Run record](run.json) · [Development logs](development.tar.gz)
