# The unrestricted Hw hierarchy instance

The original Hw axiom is

```text
b ∈ V(a)  ↔  ∃z. z ∈ a ∧ b ⊆ V(z).
```

Hw accepts this axiom on two independent variables followed by two generalizations. Under explicit metatheoretic double-negation elimination, the resulting closed sentence has no functional-R deduction at the proposed rank-and-bit translation. Replacing the successor-closed branch still leaves this obstruction on the stopped branch. [Certificate](Certificate.v) · [Public results](Endpoint.v) · [Literal ascription](../../../../docs/direct-r-handoff/verification/step3-witness-and-hull/Literal.v)

Fix any putative proof. Its uses of the five R axiom schemes mention finitely many numeral bounds. Choose a larger number of the form (4(k+1)+2) and give it a second representative. Arithmetic operations always return the canonical representative. Equality distinguishes the two, and order compares their projections. Every axiom instance used by the proof holds in this structure. The bound depends on the proof. In particular the bounded-enumeration axiom at the split numeral itself fails in that structure. [Split structure](Split.v) · [Soundness for finite proofs](Eventual.v)

The selector stops just before the split numeral. Its level tables force the capacity at that boundary. The extra representative has a unique ordinary rank interval, and its raw value differs from its rank. The empty set belongs to its hierarchy level. An incoming bit edge would express the extra representative as an arithmetic sum, which always returns a canonical value. Thus there is no member to witness the original existential. [Boundary and capacity](Cutoff.v) · [Level tables](Levels.v) · [Admission and missing member](Failure.v) · [Evaluation of the original quantifiers](Instance.v)

Positive deductions for the earlier diagonal, for standard outer sets at arbitrary admitted second arguments, and for full-rank representatives remain available. The formalized Hw theorem uses an EA model with additional arithmetic properties. The remaining project obligation is an interpretation in R that transports the HFinite axioms and the project's accepted H deduction. [Standard outer argument](../RankWitness/StandardA.v) · [Uniform diagonal](../HierarchyTest/Names.v) · [Roadmap](../../../../docs/direct-r-handoff/GOAL5-ROADMAP.md#remaining-work)

To replay with the pinned optional Hw toolchain, pass a completed `HierarchyTest/replay.py` output. The new destination must be fresh. This compiles the split-structure proof, the positive controls, the two-coordinate replay and the literal probe, then recursively kernel-checks their dependencies.

```sh
python3 theories/self_consistency/hw_transfer/RankCountermodel/replay.py \
  _build/witness-next --hierarchy _build/step3-hierarchy-run/verified
```
