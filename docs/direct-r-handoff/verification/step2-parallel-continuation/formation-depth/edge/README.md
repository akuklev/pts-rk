# Rule 13 classifier conversion at the formation-end digit

`ManuscriptFormationEdge.AtSource.from_matrix` gives the source scheduler a funded site action alongside the actual `TraceEntry.entry`. For callers already holding the allocation, `AtSource.from_formation` supplies a callable rule-13 site action from the original trace frame, its existing paid digit `q`, and `Formation.rows e q R H`. It uses the raw checker of width `q` and the depth checker of width `Workspace.price q` in those rows. The action consumes the original guards, the original `Children` row, the physical parent equation and its bound by the source proof. Its continuation receives the signed packet for the two product classifiers. [Public action](../../../../../../theories/self_consistency/manuscript_step2/source_coherence/formation_depth/edge/AtSource.v) · [Exact Rocq statements](statements.txt)

## The generated witness

Let `p` be the first physical child of the lambda equality and `s` the third. Their judgments are `D ⊢ A = A′ : U_a` and `D,A ⊢ B : U_b`. The middle child is the equality of the bodies under `A`. The written proof for the right lambda’s classifier conversion is

```text
EqSym (EqProduct p (EqRefl s))
    : D ⊢ Π A′ B = Π A B : U_m
m = max(Succ a,b)
```

`Site.clause_head` checks the three premise positions against the official rule-13 head. `Site.from_guards` reads the instantiated guards of that rule. `Grade.select` constructs the original `Natural` and `Maximum` rows for the chosen grade from its two original numeral rows. `Build.raw` installs rules 8, 12 and 9 and their physical child lists. `Build.measured` proves the original `Tree` and the height checker's `Tree` on exactly the same proof code. If the first and third children have heights at most `b`, the generated proof has height at most `Succ³ b`.

`Physical.from_children` opens the genuine original row `Children[cs; codes(goals13 z)]`. It obtains the two height rows from `Original.from_tree`, then returns a bounded existential over the grade code and the proof code. Writing the bound as `cs + 3`, its two conjuncts say

```text
raw.Tree[proof; D ⊢ Π A′ B = Π A B : U_m]
Depth.tree V H proof (cs + 3)
```

Here `cs` is the encoded list of all three child proofs. For any original node equation `c = pair j (pair r cs)`, the object-EA theorem `Site.sponsor` pays `cs + 3 ≤ c`. `Interpreter.lambda_conversion` feeds the bounded witness to `ManuscriptHeightEquality.Endpoint.at_height`. At its height digit the continuation receives `OccurrenceRows.packet` at the original context depth, from `Π A′ B` to `Π A B`. [Physical construction](../../../../../../theories/self_consistency/manuscript_step2/source_coherence/formation_depth/edge/Physical.v) · [Interpreter](../../../../../../theories/self_consistency/manuscript_step2/source_coherence/formation_depth/edge/Interpreter.v)

## Widths

With incoming raw width `W`, the original numeral witnesses fit `iterate 256 W`. The literal rule heads and local registers take at most another 512 iterations. The raw receiving width therefore suffices at `iterate 768 W`, and the depth receiving width at `iterate 1024 W`. These are fixed sufficient bounds. `Trace.paid` derives `iterate 768 W ≤ q` from the accepted trace root and its digit at `i + 814·l`. The actual accepted binary supplies `76 ≤ l` through `ArithmeticCutTreeBudget.length_bound`. Monotonicity then funds the depth table at `Workspace.price q`. **This construction consumes zero additional source slots.** [Funding deductions](../../../../../../theories/self_consistency/manuscript_step2/source_coherence/formation_depth/edge/Trace.v)

`Trace.raw_credit` reads the raw bound from `TraceEntry.entry a`. The entry also carries `Workspace.price (a 0) ≤ a 18`, which `AtSource.at_entry` uses for the depth row. `AtSource.from_matrix` calls `TraceEntry.from_matrix` on its original cut and matrix hypotheses. Its continuation receives that same entry and the funded site action. Neither receiver allocation is repeated.

The deductions cover the classifier conversion of the right lambda. Constructing the right body typing under the changed binder is a separate part of original endpoint formation. The trace payment here applies to the children of the original source row at width `W`. Symbolic repeated cut, weakening and change of binder for arbitrary generated children remain separate funding obligations.

## Verification

All ten registered modules compiled with pinned Rocq 9.2 and OCaml 4.14.2 in the single-job receiving cache. A separately compiled probe checked eighteen public signatures and printed eighteen closed transitive assumption reports. The kernel rechecked each of the ten registered module objects with `-norec` and VM reduction enabled. Its context matched the existing unchanged `PTSrk.Ranks` baseline checked in the same mode. Dependencies were loaded from the shared cache. This receipt covers the new modules incrementally. [Checks, source and object hashes](result.json) · [Raw logs and probe](logs.tar.gz)
