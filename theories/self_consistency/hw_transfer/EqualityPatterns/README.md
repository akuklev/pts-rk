# Canonical cut transfer for Boolean combinations of equality

For a well-scoped Boolean combination of equalities between n variables, let φ be its universal closure. Fix any natural-number margin m. Each of the following implies the other two in constructive Rocq.

* EA proves the S translation of φ.
* EA proves the 2S translation of φ.
* Some stage b has an original annotated typing judgment ∅ ⊢ t : J(φ,m,b).

The forward construction produces a threshold and typed terms at every later stage. The reverse theorem accepts an arbitrary inhabitant of a single stage. Finite equality patterns realize every relevant tuple up to relabeling. A false pattern gives a literal finite H counterexample and an original-PTS refuter. A true test yields a proof by exhaustive equality cases in the object Hilbert calculus. Its classical rule is explicit. Standard EA soundness for Hw's negative primitive connectives is proved by stability of their standard denotations. No global double-negation elimination parameter is needed. [Equivalences](Equivalence.v) · [Object proofs](ProofTable.v) · [Constructive standard soundness](Standard.v) · [Positive and negative controls](Examples.v)

Two results also apply outside the equality fragment. A typed term at any one stage specializes to truth of the translated formula at every enumerated finite H level, using decidable satisfaction and original Bottom canonicity. A certified guard-weakening term takes the original inhabitant as its argument and produces a term at each later stage. Recovering an EA proof from arbitrary such terms beyond the fragment is open. [Finite truth](FiniteTruth.v) · [Stage promotion](Stages.v) · [Optional Hw loadpath and kernel audit](../../../../docs/direct-r-handoff/verification/diagram-goals/README.md)

The Π₁ scope is material. For the closed sentence ¬∀x∀y (x=y), EA proves the cut translations using zero and one. That source argument invokes Hw’s classical model completeness. The singleton at level zero gives a constructive proof that the canonical PTS classifier has no inhabitant at any margin or stage. Thus the same classifier cannot support forward transfer of all first-order sentences even in classical metatheory. [Language boundary](LanguageBoundary.v)
