# Transport under an arbitrary changed declaration

A completed right domain formation, the original signed domain equality, and the body’s original proof tree suffice to transport any typing or typed equality across the declaration. The terms and their displayed classifier are preserved under any common dependent suffix. The output is a physical code accepted by the original checker. On the public schedule, the affected variable can be repaired at the next width once the signed comparison between the two actual lookup results is available there. [Certificate transport](src/BinderTransport/Transport.v) · [Checked codes](src/BinderTransport/Checked.v) · [Public lookup](src/BinderTransport/PublicLookup.v)

## Inputs and bound

Write the original inputs as follows. The suffix Δ consists of the same sequence of scoped declarations on both sides. Its types may mention the changed variable. The input body tree carries the well-formedness evidence for its old context.

| Code | Original judgment |
|---|---|
| r | Γ ⊢ A′ : U_rgrade |
| e | Γ ⊢ A = A′ : U_a |
| p | Γ,A,Δ ⊢ t : T, or Γ,A,Δ ⊢ t = u : T |

For either judgment, `typing_ok` or `equality_ok` constructs an accepted tree with exactly the same conclusion in Γ,A′,Δ. The code API accepts arbitrary formation and equality grades. The manuscript endpoints use the formation at the grade of the domain equality. At the certificate level, `move_t` and `move_e` take just the root destination well-formedness certificate w and the reverse comparison b. Their weighted output height is at most `hw(w) + (1 + he(b)) · height(p)`. Lifting the frame through Δ adds no separate charge. When a lookup hits the changed declaration, the proof weakens the signed edge along its actual embedding into the destination, uses the destination variable rule, and applies typing conversion. [Height and frame](src/BinderTransport/Transport.v)

Write |c| for the raw arithmetic encoding of c. With the forward signed input of the table, the output’s weighted height and both serialized sizes have these bounds.

```text
H = 1 + |r| + (2 + |e|) · |p|
raw encoding and binary encoding ≤ 2^(32 · 4^(512^(H+1)))
```

The successor on the formation pays for the extended context. The two successors on the signed edge pay for symmetry and lookup conversion. The proof uses the exact input-code round trip after checker reconstruction. For each such original input, `ground` yields an EA deduction of the original Tree trace assertion and both inequalities at the corresponding numerals. The displayed ceiling bounds serialized proof codes. A projected public checker also needs a derivation that fits its assigned carrier. [Input price, serialization and ground EA deductions](src/BinderTransport/Checked.v)

## The manuscript right endpoints

| Original zero-based checker tag | Checked use of transport |
|---|---|
| 12, product equality | Move the completed right codomain formation B′ : U_b from Γ,A to Γ,A′ and construct Π A′ B′ at U_max(a+1,b). |
| 13, abstraction equality | Move the family formation and the completed right body u : B to Γ,A′. Construct the abstraction there, form Π A′ B = Π A B by congruence, and convert to the original displayed type Π A B. |
| 15, equality conversion | Both premises already share a context. A body ending in this rule can itself be moved through Δ, including both premises and its displayed classifier. The existing source-packet result handles completion of the tag-15 node. |

All three endpoint constructions carry explicit height bounds. The open beta example changes `(λ z : U₀. T) U₀` to the earlier variable T, under Γ = (T : U₀). Its shared suffix contains an application whose argument is the changed variable. The affected lookup in the destination is literally variable 2. An original tag-15 equality under that suffix yields an accepted signed tree at the old, twice-shifted classifier. [Endpoint proofs](src/BinderTransport/Endpoints.v) · [Open witness](src/BinderTransport/Boundary.v) · [Tag-15 source packet](../../source-packet/CHECKS.md)

## What the public slot still needs

At `W = LogWidth.wide b (Succ i)`, `PublicLookup.root` and `next` assemble both original lookup rows for arbitrary declaration codes and arbitrary shift outputs, at the 29 November common-suffix register budget. Each new extension uses its actual zero-cutoff shifts. `repair` takes the destination WF membership, a forward signed membership X = Y : U_g in that same destination context, the actual destination lookup Y, the two classifier scopes, and the original depth, context, index, strict-index and grade guards. It derives the variable and sort scopes and fires original tags 3, 9 and 7 to type the occurrence at X. Here X is the source lookup result. The public theorem is schematic over arithmetic terms, including the grade and suffix index. Its radius and register premises appear in the declarations. [Same-slot EA deductions](src/BinderTransport/PublicLookup.v)

The source-tree completion interface must make the right domain formation and the signed domain edge at its displayed grade available as physical child data, together with the old-context right body or codomain typing. For tag 13 it also needs the family formation. The native transformer builds the weakening of the edge internally. The remaining uniform EA step is to obtain that transported comparison from the completed child for each visited suffix, tie its endpoints to the actual shifted lookups, and perform the bounded traversal of the supplied original tree. On the public route these memberships, raw guards and register bounds must be available in the adjacent checker. This package supplies the variable step there and the fixed-height code estimate on the manuscript route. Public coverage remains 13/16.

The comparison has a necessary semantic consequence independent of the chosen transformer. `necessary_lookup` proves that every accepted destination typing of a variable at its old classifier forces beta-convertibility to the actual destination lookup. In the empty prefix both U₀ and U₁ are formed at U₀. The old variable has an accepted proof at U₀ under the first declaration, while every proposed proof code for that judgment under the second is rejected as a witness. Variable inversion and sort injectivity establish the obstruction. This demonstrates the need for compatibility. A different algorithm could reconstruct a witness for it. [Necessity and counterexample](src/BinderTransport/Boundary.v)

## Verification

Run `bash replay.sh` from this directory with the pinned 29 November Linux worker caches. The driver makes fresh local and worker scratch directories and uses the worker’s existing compile, object-inspection and kernel-check helpers. The eleven sources under `src/CutTransform/` are unchanged inputs from the existing cut-transform experiment. The five new sources are under `src/BinderTransport/`. [Replay driver](replay.sh) · [Kernel audit](audit.py)

Fresh acceptance on l2hab used Rocq 9.2 and OCaml 4.14.2. All 14 new assumption reports and 14 supporting reports closed. Of 2,895 loaded objects, the final kernel run checked 111 directly and matched the other 2,784 to previous kernel-checked SHA-256 inventories. Dependency digests agreed throughout. Both kernel context summaries matched the pinned pristine upstream check, which lists only inherited dependent functional extensionality. Every final stage exited 0. The run launched at 2026-11-30T04:24:28Z, the worker command returned at 2026-11-30T04:25:56Z, and retrieval finished at 2026-11-30T04:25:58Z. All 15 files in the earlier public manifest verified again. [Machine receipt](receipt.json) · [Final commands, assumptions, hashes and kernel logs](linux-evidence.tar.gz) · [Development attempts](development.tar.gz)
