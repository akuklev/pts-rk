# The Hw DoubleS guard and the project tower domain

`hilbert_guard_equivalence classic` supplies the exact premise of `HWFormulaAlignment.consistency_alignment`. Its two projections derive the free-variable implications in the original `Provable TEA`. The only classical input is the explicit argument `classic : forall P : Prop, ~~P -> P`. Each proof establishes validity in every original relational EA model, applies the bundled `ea_model_semantic_completeness` to the universal closure, and instantiates the universal at `Var 0`. Scoping at one free variable justifies that final substitution. [Hilbert proofs](HilbertGuard.v) · [Formula alignment](../../../../../theories/self_consistency/hw_transfer/HWFormulaAlignment.v)

## Tower witnesses

| Detail | Hw | Project |
|---|---|---|
| Half of the guarded input `p` | `p = h+h` or `p = S(h+h)` | Same floor half, including odd inputs |
| Tower at height zero | 0 | 2 |
| Field zero | Final value `z` | Initial value 2 |
| Field extraction | Shift by `b*i` bits and keep `b` bits | Same quotient and remainder |
| Trace capacity | State bound and field width both equal `z`. The internal code satisfies `c < 2^(z*(n+1))` | `h ≤ M`, `b ≤ M+1`, `T ≤ 2^((M+1)^2)`, with every row bounded by `M` and an explicit final digit query |

At project height `h` the same endpoint occurs at Hw height `h+2`. Project row `i ≤ h` is Hw field `h-i`; the remaining Hw fields contain 1 and 0. At width four, project height one has a valid table 66 with low-to-high fields [2, 4]. Hw height three accepts 292 with fields [4, 2, 1, 0] and rejects 66. Both the shifted graph theorem and this failure of literal table reuse were checked. [TowerComparison.v](TowerComparison.v)

For `DoubleS(p) → D(p)`, extend the Hw tower twice and call the new endpoint `z`. Set `M = h+z` and `b = M+1`. The bounded lookup formula reads field `j` of the extended trace where `j+i=h`. Bounded tabulation supplies the internally coded table even for nonstandard `h`. Two division decompositions supply the project's bounded digit witnesses. The proof verifies the workspace inequality, initial row, exponent transitions and final digit. [GuardRecode.v](GuardRecode.v) · [EncodedGuard.v](EncodedGuard.v)

For `D(p) → DoubleS(p)`, induct on the row index with the bounded formula asserting that a decoded row value `x ≤ T` has an Hw tower ending at `x` two heights later. The induction uses the project's initial and successor row deductions through `HWDeduction.closed_proof`. Downward closure at the last row supplies an Hw tower of height `h`. These inputs precede the consistency deduction. [ProjectToHw.v](ProjectToHw.v)

## Direction and Step 2

To feed a project deduction of `C` over `D` into the forward Hw theorem, an arbitrary Hw-guarded proof number and trace need to satisfy `D`. This uses `DoubleS → D`. To use a rejection on DoubleS for arbitrary project-guarded inputs to the same matrix, the outer direction is `D → DoubleS`. Hw's relational translation keeps equality and order, reads the zero predicate as equality to zero and puts the output last in the successor, exponent, addition and multiplication graphs. It guards each universal binder. The project matrix also guards its bounded computation witnesses. Its EA absoluteness proof uses downward closure for both bounded universal and bounded existential quantifiers and requires both free inputs to lie in the domain. Boyle's alignment transports the full sentence through the two Hilbert implications. [ArithmeticCutCheckerTrace.v](../../../../../theories/self_consistency/ArithmeticCutCheckerTrace.v) · [HWFormulaAlignment.v](../../../../../theories/self_consistency/hw_transfer/HWFormulaAlignment.v)

The particular Hw consistency proof exposes a shorter *conditional* route. `HConsistencyNativeComplete.PrfCntH_native_cut_rejection` rejects any raw, internally accepted THFinite contradiction packet in DoubleS. To use it, it suffices to turn each pair `D(p), D(w)` satisfying the project checker matrix into some `q` with `DoubleS(q)` and `PrfCntH(q)`, in every original EA model. This removes the need to bound the extra normalization witness in `PrfCntPredH`. The published implication `PrfCntPredH_cut_sound` goes from the normalized guarded predicate to raw acceptance. A positive compiler with a proved bound such as `q ≤ w` would suffice by downward closure. The existing trace bound only gives `p+p ≤ w`. [ArithmeticTraceCutWorkspace.v](../../../../../theories/self_consistency/ArithmeticTraceCutWorkspace.v)

The missing compiler must preserve the original annotated PTS rules and conversion and end at Hw's exact contradiction, `Ex (Not (Eq (Var 0) (Var 0)))`. Hw's coded finite truth validates Hilbert axioms, modus ponens and generalization for the frozen packet language. Its construction already takes a hypothetical accepted Hw packet. Applying that lemma directly to a PTS trace would assume the missing translation. A literal interpretation of `t : A` as Ackermann membership of the respective denotations also fails on the closed rule instance `𝓤 0 : 𝓤 0`. Hw's `eaa_member_successor_bound` would give `S(a) ≤ a`. The guard proofs use neither checker rejection nor PTS consistency. The project EA deduction of `ArithmeticCutCheckerTrace.consistency` remains an input to the proposed final composition. [Original sort rule](../../../../../theories/Typing.v) · [Rank sorts](../../../../../theories/Ranks.v)

## Acceptance and provenance

The five proof roots passed a fresh build with the Dune cache disabled on Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1. All 13 requested transitive assumption reports are closed. Recursive `rocq check -bytecode-compiler yes -o` checked 392 libraries. Its full context summary matches the fresh pristine `PTSrk.Ranks` check at `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. Both library-wide contexts list functional extensionality. The five-root run began before the separate `Step2Certificate.v` root was added. [Acceptance and object hashes](acceptance.json) · [Stage commands, timestamps, logs, input hashes and driver at launch](evidence.tar.gz)

The joined Hw archive has SHA-256 `3962fead6c47193d6292131027a06364cb5873e4b3d9f79d43a097cc19891ef0`. Every staged Hw and third-party source was matched to its entry in the archive index. The bundled FOL sources use revision `4e5702240aa0cae803dbb2d4bc5a4b7744fef217` with the bundle's recorded patch to MPFacts. The Undecidability revision is `806690d024009b11a4e4e6354f8ee63bdcacc3a6`. The sole additional compatibility edit in scratch changes the qualifiers on `Injective` and `Surjective` in `PSL/Prelim.v` from `FinFun` to `Finite`. The original SHA-256 is `a7c329bddb0e742c0ad3cccb6d3986b88c278bd9bdb51d76eff374f9f785cf90` and the compiled source hashes to `5620e30edf9d505c4effc0433db70e2e9a114fed97d99b2bf02dbb4430a097d9`. The historical native report under `roots/repository/build/refactor-native-mathematics-01/report.json` has SHA-256 `501d1f5e28b4cd5a749ed1b30414f8ef3eeb96bbe3a404e54f2c2372fb591855` and records the original Rocq 9.0.1 lineage. The fresh recursive check covers the guard dependencies. The investigation of the separate native H consistency proof used its archived sources and validation record. [Bundle join](../join.json)

From the repository root with the joined archive and restored sources in place, select the five acceptance roots and supply a fresh scratch path.

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/cut-bridge/replay.py \
  --guard-only _build/hw-nov30/cut-bridge/replay-guards
```
