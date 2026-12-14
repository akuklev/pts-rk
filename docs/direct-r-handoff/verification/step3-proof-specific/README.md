# A proof of the single translated consistency sentence

**Decision. Resume the uniform arithmetic construction.** The experiment recovered a shared translation template for the exact zero-margin Hw sentence and a direct, kernel-checked H deduction under explicit metatheoretic double-negation elimination. It ended with two inputs outstanding for the shortcut. One is an identification of the remaining template predicates with the chosen interpretation in Robinson R. The other is a finite R deduction at that instantiation, or a practical Hw producer from which its required axiom instances can be read. The paper-level derivability argument already applies. [Receipt](receipt.json) · [Roadmap](../../GOAL5-ROADMAP.md#remaining-work)

## What the actual formula demands

Fix (P) to the native `full_nat_translation 0 encoded_C`. Rocq proves that every term in (P) is a variable and each atom is equality or membership. The result uses the native templates and their behavior under substitution. For the scoped translation, changing the entire hierarchy graph while fixing the domain, equality and membership leaves the resulting formula literally equal. The actual three-line hierarchy proof exercises the graph. [Source syntax theorem](Target.v) · [Scoped translation and proofs](Fields.v)

We rendered both roots with the same clauses and chose literal arithmetic equality to test the identity-preserving presentation. Each universal introduces the domain predicate on the newest variable. All 305,756 entries of the pinned source table yield a closed 348,685-node template containing 43,077 distinct universals, 369 distinct equality atoms and 155 distinct membership atoms. The first open predicate in a root-first traversal is `D(#0)` at the outer universal. The first source membership row uses two independent variables. Filling `D` and `M` with the chosen unary domain and binary membership formulas, including agreement on the interpretation of equality, would specify this target. The printer writes symbolic predicates at these places. The archived bytes document an executable rendering. The Rocq results concern the original mathematical syntax. [Printer](template.py) · [Original table and independent binding to the target](../hw-transfer-2026-11-30/sharing/translated/README.md)

On Visser’s stopping branch the domain comes from the size of the selected model and membership from its coded atomic diagram. On the successor-closed branch the proof passes through interpreted arithmetic, consistency on a definable cut and the Henkin–Feferman interpretation. The missing target-language clauses are which codes represent admitted Henkin elements and when the completed theory affirms the membership atom for two such codes. For an identity-preserving presentation the choice of representatives must also validate the use of literal equality. The paper supplies existence and references for these choices. The restored development supplies the stopped realization. I found no matching implementation of the other branch. [Visser, Theorem 5.1](https://research-portal.uu.nl/en/publications/why-the-theory-r-is-special/) · [Henkin interpretation and cut, Theorem 4.1](https://arxiv.org/pdf/1803.03937#page=4) · [Pakhomov, Appendix A](https://arxiv.org/pdf/1907.00877v2#page=24) · [Checked stopped realization](../../../../theories/self_consistency/hw_transfer/Algebraic/Actual.v)

The second test used the original `HV(Var 0, Var 1)` axiom followed by two generalizations. Translating (b∈V(a)) introduces a fresh admitted result and tests the graph on the lifted input before querying membership. The resulting hierarchy template has two distinct graph atoms. Rocq reduces the three-line replay requirement to one instance of the translated axiom under two successive domain assumptions. This gives a precise use for the hierarchy graph in proofs even though the conclusion (P) omits it. Which instances a particular proof of (P) uses remains open. [Hierarchy certificate](../../../../theories/self_consistency/hw_transfer/RankCountermodel/Certificate.v) · [Reached instance](Fields.v)

## Can we read or produce proof lines?

| Test on the restored Hw implementation | Result |
|---|---|
| Five shared identity lines on the exact target table | Accepted for (P→P). The same lines and the variant claiming (P) on their last line were rejected for (P). |
| Shipped 226-line successor proof | Accepted at its own theorem. Its last line reached 182 pairs of line and generalization depth. The checker rejected it for (P). |
| Three hierarchy lines | Accepted at their own theorem with one reachable hierarchy axiom under two generalizations. Rejected for (P). |
| Reference search enumerating numerical packet codes | Rocq proves that every stage of width at most (2^{\mathrm{formula\_bit\_length}(P)}) returns empty. The frozen native census gives exponent 243,903,160,052 after subtracting the codec sentinel. This is a lower bound for that enumerator alone. |
| Direct evaluation of the conservation proof | The new Rocq term takes the original guarded EA deduction straight to H provability under explicit DNE. The untrusted reader correctly read an existential witness under DNE and both generalizations above the actual hierarchy axiom. On the real deduction, at ceilings of 1, 5, 100 and 400 million evaluation steps, every run stopped before returning a Hilbert constructor. The largest run had visited 117 constants, with zero invocations of the supplied classical continuation. |

The large run last visited natural-number equality. The measurement identifies the limit of this evaluator and gives no lower bound for a producer that shares more computation or generates different lines. A future exact R certificate can be checked directly without recovering the Hw lines. [Direct term](Direct.v) · [Search-stage proof](Search.v) · [Candidate checker and reachable lines](candidates.ml) · [Untrusted reader controls](Inspect.v) · [Native size census](../hw-transfer-2026-11-30/size/CHECKS.md)

## Verification and reproduction

Rocq 9.2 checked four new proof units. Their nine printed assumption reports closed. The final kernel run loaded 5,139 libraries, checked 14 directly and matched the other 5,125 by SHA-256 against accepted objects. Its context matched a fresh 150-library pristine build. The separate producer plugin only inspected evaluation results. Its three compatibility edits adapt the archived plugin registration to Rocq 9.2. The selected Hilbert lines went through the original extracted proof checker. [Receipt](receipt.json) · [Kernel verification](verify.py) · [Diagnostic runner](diagnose.py) · [Compatibility patch](rocq92.patch)

From the repository root with the documented pinned switch, restored Hw workspace and accepted zero-margin load path available, run the following. Substitute the absolute verification directory printed by the first command for `AUDIT_DIR`.

```sh
python3 docs/direct-r-handoff/verification/step3-proof-specific/verify.py
PYTHONDONTWRITEBYTECODE=1 python3 docs/direct-r-handoff/verification/step3-proof-specific/diagnose.py AUDIT_DIR
```

The evidence archive includes both compressed translation templates, the original hierarchy export, candidate verdicts, evaluator logs, source and object hashes, command records, coverage and pristine comparison. [Archived evidence](evidence.tar.gz)
