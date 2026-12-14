# The two-line H hierarchy test

Hw accepts the original two lines, the hierarchy axiom with arguments `a,V(a)` followed by generalization over `a`. In set notation the resulting sentence is

```text
∀a. V(a) ∈ V(a)  ↔  ∃z. z ∈ a ∧ V(a) ⊆ V(z).
```

`Names.checked` proves checker acceptance and an empty-context deduction of the translated sentence in functional Robinson R. The previous ordinal interpretation still refutes its own translation of these same lines. [Positive endpoint](Names.v) · [Literal checker test](../UniformTest/Hierarchy.v)

* On the stopping branch, R selects the boundary height and its capacity. All the source quantifiers use that capacity. A representative consists of a raw Ackermann code and the code of the complete set at its rank. The rank search picks an unambiguous consecutive tower interval and defaults to the raw code if the required interval cannot be selected. R proves that every raw carrier element has exactly one rank coordinate. At **every standard raw code** and any selected boundary, R proves that the coordinate is the Appendix A hull. [Finite deduction](Replay.v) · [Totality and uniqueness](CarrierLaw.v) · [Internal standard-input theorem](Controls.v)
* On the successor-closed branch the names are closed terms `V^j(c)`. The constant carries its raw code and rank. Applying `V` increments the depth field. R proves closure of the constructor, agreement of membership with the represented rank diagram, and the witness property used by the subset test. If `z ∈ a`, the name `V(z)` belongs to `V(a)`, while `V(z) ∉ V(z)`. Instantiating the actual subset quantifier with this name rules out the existential. [Name constructors](Names.v) · [Arithmetic diagram and named witness](Diagram.v)

The original diagonal has two false sides. An independent-argument control takes `a={∅}` and `b=∅` in the open Hw law. R proves both sides separately on each branch, using `z=∅`. A further control proves that the names for `2` and `V(2)` are unequal and that `0 ∈ V(2)`. [Positive existential](Positive.v) · [Ground controls](Controls.v)

In ordinary natural-number arithmetic the interval search and bit predicates recover the Ackermann rank and membership. Name equality, membership, and the unary constructor agree with these operations at every admitted name. For two unrestricted natural-number codes the resulting structure satisfies the full hierarchy law. The proof of that last statement uses standard arithmetic. A subsequent test proves unprovability of the full two-argument axiom for the proposed R translation under explicit metatheoretic DNE. A fresh representative beyond the numeral bounds of a candidate proof defeats the stopped branch at its forced capacity. The standard-input and diagonal theorems above still apply. The selected finite-model and internal Henkin constructions remain open. [Original axiom and unprovability](../RankCountermodel/Endpoint.v) [Finite ranks](Readback.v) · [Term-name semantics and full standard law](TermReadback.v)

From the repository root, use a fresh output directory with the pinned optional Hw toolchain.

```sh
python3 theories/self_consistency/hw_transfer/HierarchyTest/replay.py _build/hierarchy-test-next
```

The driver rebuilds the earlier controls and new sources, reruns the explicit statement ascriptions, recursively checks the loaded kernel libraries, and compares the assumption context with the accepted pristine digest. [Run receipt](../../../../docs/direct-r-handoff/verification/step3-hierarchy-test/receipt.json)
