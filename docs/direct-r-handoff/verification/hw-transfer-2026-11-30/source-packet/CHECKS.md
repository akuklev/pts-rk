# Manuscript Step 2 · original equality conversion

Rule 15 now returns a complete signed source packet in bounded EA. This is the equality-conversion row in the proof of the Zermelo revision’s lemma labelled `lem:source-elaboration`. The construction uses both original child certificates. Each generated typing tree has literal rule 7 at its root. [Conversion.v](Conversion.v) · [SourceRule.v](SourceRule.v)

## Checked statement

Let `P(d,D,t,u,A,g,p)` abbreviate the four code/judgment pairs in `Conversion.claims`. In order, the codes `p 0, p 1, p 2, p 3` prove `t = u : A`, `t : A`, `u : A` and `A : U_g` in the original context encoded by `d,D`. The abbreviation `saved(V,P)` asserts the bounded existence of one original least checker at carrier V containing each literal `Tree[code,judgment]` row. Reading a packet into a larger checker preserves every proof code. [Packet.v](Packet.v)

For arbitrary arithmetic terms and code families p and q, the premises are

- an original checker `model Q R (Succ Q)` and `V ≤ Q, W ≤ Q`.
- the seven original rule-15 facts in R at Q, namely `Natural[d,n]`, `Context[n,D]`, `Scope[n,t]`, `Scope[n,u]`, `Scope[n,A]`, `Scope[n,B]`, and `Natural[g,gv]`.
- the first child `saved(V,P(d,D,t,u,A,a,p))` and the second child `saved(W,P(d,D,A,B,U_g,h,q))`.

Put `K = Seed.pad (Seed.pad Q)` and `r = Conversion.result_codes d D t u A B g p q`. The conclusion is the single EA conjunction

```text
capacity(K) ≤ iterate 34 Q  ∧  saved(K,P(d,D,t,u,B,g,r)).
```

The parent proof codes have the following exact construction. Each child list is ordered. The grade g is the one in the second equality child and in the original numeral guard.

| Parent field | Original output judgment | Construction |
|---|---|---|
| r 0 | t = u : B | Tag 15 with children p 0 and q 0 |
| r 1 | t : B | Tag 7 on subject t with children p 1 and q 0 |
| r 2 | u : B | Tag 7 on subject u with children p 2 and q 0 |
| r 3 | B : U_g | The original code q 2 |

`SourceRule.source_rule` gives the inference in any EA context. `SourceRule.deduction` proves `derives [] (inference Q R V W d D n t u A B a g h gv p q)`, and `SourceRule.inference_bounded` proves `bounded` for that same implication. The parameters here are schematic. `SourceRule.proper_children` proves both `Succ (p 0) ≤ r 0` and `Succ (q 0) ≤ r 0` in EA. [Exact declarations](SourceRule.v)

## Price and reuse

One pad emits the literal rule rows. The second builds the original `Children` and `Tree` rows from the supplied physical codes. Each pad costs at most 14 additional exponentials. Thus `checker_price` proves `K ≤ iterate 28 Q`, and `storage_price` bounds `capacity(K) = 2^(2*(K+1))` by `iterate 34 Q`. All four output rows share the table. Their codes can be read by the next source inference. [Grafting](Graft.v) · [Checker and storage deductions](SourceRule.v)

For callers of the starting receipt, `Receipt.receipt_field` takes a saved packet and an index identifying the pair (c,j), and returns both `CallerEdge.stored V j` and `Complete.witness V j`. The adapter invokes the starting receipt’s `SourceTree.write_tree`. If that regeneration is requested at the new parent, `Receipt.regenerated_price` bounds `Storage.table_bound K` by `iterate 81 Q`. [Receipt.v](Receipt.v)

## Verification and continuation

Working HEAD was `2990dd5527a4f6fad99f72a3fceb97a96f1209bd`. Development scratch was `_build/source-packet-conversion.esfkcHSo`. Fresh acceptance in its `accept-as5retge` subdirectory compiled five modules and closed all 14 transitive assumption reports using Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1. The independent kernel checked all five new objects, the starting SourceTree object and 13 additional imported objects. The remaining 3,173 object hashes matched the existing certified-public-root kernel receipt. This accounts for all 3,192 loaded objects. Both kernel context summaries matched a fresh recursive check of pristine PTSrk.Ranks at revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. [Acceptance and object counts](acceptance.json) · [Commands, logs, hashes and development attempts](evidence.tar.gz)

To repeat acceptance from the repository root with the installed starting-receipt dependencies, run

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/source-packet/audit.py _build/source-packet-conversion.esfkcHSo
```

The driver creates a fresh absolute scratch directory, rebuilds pristine Ranks in a fresh Dune directory and rechecks the five modules and dependency inventory. The verification scope is this Step 2 rule. The next open source-packet case is transporting a right codomain formation under a genuinely changed binder. Uniform induction over the original rules and public Step 2 bounded soundness remain open.
