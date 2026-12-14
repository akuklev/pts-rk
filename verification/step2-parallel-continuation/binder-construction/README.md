# Uniform changed-binder construction in object EA

Original rule 13 now has a complete packet builder for every scheduler block of at least 814 levels. It converts the right lambda to the parent’s literal classifier. [Rule-13 proof and replay](lambda-equality/README.md)

The current source-site interface constructs the raw rows from the literal rule-12 and rule-13 guards. The original three-tree constructor and its earlier verification are documented below. [Current theorem, scheduler contract and verification](raw-sites/README.md)

For an arbitrary original typing or signed equality tree under Γ,A, bounded EA constructs an original tree for the same judgment under Γ,N. The theorem takes three physical derivation rows and a finite set of original syntax-operation rows in one least checker. The body may itself contain binders, beta steps and equality conversions. The root statement changes the last declaration of the context. It applies directly to the right codomain in manuscript rule 12 and to the right body and family in rule 13. [Source-tree interface](../../../theories/self_consistency/manuscript_step2/binder_construction/SourceTree.v) · [Induction interface](../../../theories/self_consistency/manuscript_step2/binder_construction/Induction.v)

## Checked statements

```coq
SourceTree.construct G Q R q v :
  derives G (model Q R (Succ Q)) ->
  derives G (SourceTree.evidence q v R Q) ->
  derives G (SourceTree.result q v Q).

Induction.bounded_inference q Q R v :
  bounded (Induction.inference q Q R v).

Induction.closed q :
  derives [] (Nat.iter 24 All (Induction.inference q (Var 22) (Var 23) Var)).
```

The boolean selects typing for `false` and signed equality for `true`. The 24 quantifiers bind every numerical parameter, including the proof codes and input checker. The matrix says that a least model and the input evidence imply both the output checker storage bound and bounded existence of the transformed original tree. EA proves each choice of the judgment kind. The following are the three input `Tree` rows, where `J` is the selected judgment.

| Code | Judgment in the original checker |
|---|---|
| r | Γ ⊢ N : U_a |
| e | Γ ⊢ A = N : U_g |
| p | Γ,A ⊢ J, where J is t : B or t = u : B |

The conclusion preserves the displayed classifier B and, for equality, both endpoints in their original order. The right-formation grade a and comparison grade g are independent. Only the three input rows carry derivations. [Exact row definitions](../../../theories/self_consistency/manuscript_step2/binder_construction/SourceTree.v)

## Syntax data required by the constructor

Write E for Γ,N and write X,Y for the ordinary zero-cutoff shifts of A,N. Write t₁,u₁,B₁ for the ordinary cutoff-one shifts of t,u,B. The parameters d, ds and dd encode the depths n, n+1 and n+2. The exact 22 value slots of `v` are

```text
n d ds dd Γ A N a av g gv X Y t u B t₁ u₁ B₁ r e p
```

`SourceTree.rows` contains 21 original raw facts. They record the two input depths, Γ and Γ,A, the scopes of A and N, both grade numerals, the five named shifts, the scopes of t,u,B, the zero numeral, the lookup of variable zero in E at Y, the scopes of Y and U_g in E, and the numeral for the double extension at the expression `Succ (Add n (Succ Zero))`. The typing specialization can give u=t and u₁=t₁. [Original syntax rows](../../../theories/self_consistency/manuscript_step2/binder_construction/SourceTree.v)

The other nine raw facts are `PhysicalCut.guards`. They give the depth numerals and context rows for E and E,X, the scopes of X and variable zero in E, and the three original substitutions of variable zero into t₁,u₁,B₁ at cutoff zero with literal results t,u,B. One numeral row overlaps the first list. These premises concern syntax only. The construction allocates the offset, substitution and projected tables internally. A caller starting with just the three `Tree` facts still needs a uniform construction of this raw data, especially the insertion and deletion identity at adjacent cutoffs. [Cut guards and physical code construction](../../../theories/self_consistency/manuscript_step2/binder_construction/PhysicalCut.v)

## Why the arbitrary body can move

1. The right formation tree supplies prefix well-formedness and original rule 1 forms E. Bounded induction on the signed input tree weakens A = N along Γ → E. Its exact images are X and Y. Original rules 3, 9 and 7 type the newest variable at X in E. The four local rule instances reuse the rule-15 graft and its typing conversion. [Graft instances](../../../theories/self_consistency/manuscript_step2/binder_construction/LocalRules.v) · [Assembly](../../../theories/self_consistency/manuscript_step2/binder_construction/ChangedBinder.v)
2. Inverting the actual body tree under Γ,A recovers a proper formation subtree for A and the numeral for its grade. Ordinary bounded weakening moves this formation to E. Lifting the insertion through the old binder then takes the entire original body into E,X, at t₁,u₁,B₁. Both the weakening and the cut providers cover all sixteen original rules. [Body inversion and insertion](../../../theories/self_consistency/manuscript_step2/binder_construction/Insertion.v) · [Signed weakening](../../../theories/self_consistency/manuscript_step2/binder_construction/Weakening.v)
3. The projected completeness theorem regenerates the reindexed body and the converted variable as two physical codes in the same original checker. They initialize the original cut directly. Substituting the converted variable removes X and the three raw substitution facts identify the output at the original expressions. A final regeneration gives a bounded physical tree. [Two-row cut initialization](../../../theories/self_consistency/manuscript_step2/binder_construction/CutRows.v) · [Regeneration and cut](../../../theories/self_consistency/manuscript_step2/binder_construction/PhysicalCut.v)

## Use at an induction node

`Induction.read_children` reads singleton saved packets at three independently chosen carriers Vr, Ve and Vp. They must each fit Q. Given the two raw syntax packages in the checker at Q and a caller's original checker S at W with `output_width Q ≤ W`, it derives

```coq
actual W S (claim q v)
= BEx W (fact (shift_term S) (Succ (shift_term W)) Tree
              [Var 0; shift_term (claim q v)]).
```

Thus the next inference can open a bounded witness and graft that very code. Write D for `OriginalCutAllocation.Price.destination` and C for `TreePilot.Complete.carrier`. The actual output width is C(D(C(D(Q)))). EA bounds `ArithmeticFiniteSetActions.capacity (Succ (output_width Q))` by `iterate 601 Q`. The budget is for the constructor once the named raw rows fit Q. The four stages charge 250, 48, 250 and 53 levels, with final storage included. The manuscript's complete source-rule induction and the cost of preparing all the raw site data from a smaller carrier remain open. [Physical row consumer and price](../../../theories/self_consistency/manuscript_step2/binder_construction/Induction.v)

## Right endpoint of product equality

The rule-12 specialization reads two four-field signed packets. The domain packet proves Γ ⊢ A = N : U_a. The family packet proves Γ,A ⊢ L = K : U_b. Each packet contains its equality, left typing, right typing and classifier formation. The constructor reads the three physical tree codes `pd 2` (right domain), `pd 0` (domain equality) and `pb 2` (right family). Write v for `RightCodomain.slots n d ds dd D A N a av X Y K b K1 pd pb`. This specializes t and u to K, their two images to K1, the classifier and its image to U_b, and g to a. Abbreviate the following common premises by H. Each line denotes derivability in G.

```text
model Q R (Succ Q)
SourceTree.rows v R Q
PhysicalCut.guards R Q (SourceTree.cut_slots v)
Vd ≤ Q, Vb ≤ Q
Packet.saved Vd (Conversion.claims d D A N (U a) hd pd)
Packet.saved Vb (Conversion.claims ds (dom D A) L K (U b) hb pb)
model W Rw (Succ W)
Induction.output_width Q ≤ W
```

In this notation the two checked statements are

```text
RightCodomain.from_packets
  H ⇒ derives G (Induction.actual W Rw (tj ds (dom D N) K (U b)))

RightCodomain.product_endpoint
  H, model P T (Succ P), model P₂ S (Succ P₂),
  fact Rw (Succ W) Natural [b;bv],
  fact Rw (Succ W) Maximum [Succ av;bv;mv],
  fact Rw (Succ W) Natural [m;mv]
  ⇒ derives G (Induction.actual P₂ S (tj d D (binary TPi N K) (U m)))
  where P = Seed.pad W and P₂ = Seed.pad P.
```

The input syntax supplies `Natural[a;av]`. The returned proof code has an original product-formation node with the physical domain code and the constructed right codomain as ordered children. This constructs the right endpoint component of the rule-12 packet. Completing the entire packet also requires the other fields and the common source-induction budget. [Exact Rocq statements and graft](../../../theories/self_consistency/manuscript_step2/binder_construction/RightCodomain.v)

## Verification and replay

Run from the repository root with the pinned local switch and the earlier original cut, offset and signed-packet objects installed at the qualified paths in the manifest. The driver creates an isolated acceptance directory. It builds pristine upstream Ranks in a separate fresh Dune directory, compiles the new sources, checks their assumptions and compares the kernel context and dependency hashes to the audited baseline. The ten manuscript sources live in their assigned subtree. The working tree is uncommitted. [Driver](verify.py) · [Load paths](loadpath.json)

```sh
python3 verification/step2-parallel-continuation/binder-construction/verify.py "$PWD/_build"
```

Fresh local acceptance on 30 November 2026 passed on working HEAD `2990dd5527a4f6fad99f72a3fceb97a96f1209bd` with Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1. All ten modules compiled. All 22 transitive `Print Assumptions` reports closed under the global context. The independent kernel checked ten new objects and seventeen supplemental imports. The other 3,173 loaded object hashes matched the prior kernel inventory, accounting for all 3,200. The two kernel context summaries match the freshly built pristine `PTSrk.Ranks` at `723cf2ec61c737ae82ba33d2e7db44f650122b0e` byte for byte. That whole-library summary lists dependent functional extensionality. Development and acceptance used `_build/binder-construction.sN11Hqgx` and its fresh `accept-fcw7vj77` child. [Acceptance receipt](acceptance.json) · [Commands, timestamps, exits, logs and dependency hashes](evidence.tar.gz)
