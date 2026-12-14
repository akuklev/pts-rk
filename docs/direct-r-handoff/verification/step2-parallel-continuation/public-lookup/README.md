# Changed declaration at an actual variable occurrence

Let the contexts begin with the same prefix `D` and respective declarations `A` and `B`. Append the same dependent suffix to obtain `L` and `E`. Its length `h` is a term of object EA. At index `h`, the affected variable refers to the changed declaration. The old variable clause fixes its classifier `X`.

At `W = LogWidth.wide (PublicWidth.base v) (Succ i)`, `AtVariable.at_clause` returns an original projected typing and a bounded witness for the signed comparison.

```text
E ⊢ var j : X
∃ Y ≤ W. Lookup(E, h, Y) ∧ (E ⊢ X = Y : U_g)
```

Both judgments have exactly the destination depth code `dn`. The same raw and projected tables at `W` certify the result. The grade is the actual source grade. The new classifier may differ from the old one. [Public clause theorem](../../../../../theories/self_consistency/manuscript_step2/public_lookup/AtVariable.v) · [EA output formula](../../../../../theories/self_consistency/manuscript_step2/public_lookup/Receipt.v)

## Source information used

* At the preceding public slot, the literal `rule_variable` clause identifies the occurrence, depth, subject and classifier. Its original guards give the old lookup and the strict index test.
* A four-coordinate suffix chart supplies its root and common-extension predecessor condition, and contains the cell `(h,L,E,h)`. Its cells record only syntax. The induction allows each common declaration to depend on all preceding declarations.
* At one compact original checker `Q`, the endpoint takes the signed domain row `D ⊢ A = B : U_g` and the projected destination formation `cj dn E`. Its raw guards are the base depth and context, scopes of `A,B`, the numerical grade, the final depth, the two final raw contexts and the numerical index `Natural[j;h]`. It also uses `tj d D A (U g) ≤ Q`. The final numerical depth is `(n+1)+h`. For this projected entry, `Q ≤ iterate 233 v` suffices. [Exact hypotheses](../../../../../theories/self_consistency/manuscript_step2/public_lookup/AtVariable.v)

## Derivation and cost

1. The variable clause supplies the literal old result. Lookup completion at `iterate 76 Q` constructs the new result from the compact raw destination context and the strict index test. Recovery by lookup functionality fixes the old result in that intermediate checker. Original lookup-scope preservation gives both endpoint scopes at the public deadline and field bounds pay the two registers. [Lookup guards](../../../../../theories/self_consistency/manuscript_step2/public_lookup/LookupGuards.v)
2. Bounded EA induction on the chart constructs a map for all older variables. Inverting the final raw destination context at each common extension supplies the predecessor context and actual declaration scope. The map, serialization, depth equation and final destination formation give the full frame for offset by `h+1` at cutoff zero. [Suffix induction](../../../../../theories/self_consistency/manuscript_step2/public_lookup/SuffixFrame.v)
3. The chart identifies both lookup results as offsets of the source endpoints. Replaying the original signed source tree through this frame gives the forward comparison at the original grade. The projected entry opens the source row into a physical original tree, allocates the tables and transports the comparison to the public checker. [Signed replay](../../../../../theories/self_consistency/manuscript_step2/public_lookup/SignedLookup.v) · [Physical allocation](../../../../../theories/self_consistency/manuscript_step2/public_lookup/OriginalEdge.v) · [Projected input](../../../../../theories/self_consistency/manuscript_step2/public_lookup/ProjectedEdge.v)
4. The earlier repair types the variable at `Y`, applies symmetry to the forward edge, and converts to `X` with original rules 3, 9 and 7. The physical and projected lower-level entries accept observed lookups and expose both projected conclusions. Their exact-price versions take the allocation and register inequalities directly. [Public repair](../../../../../theories/self_consistency/manuscript_step2/public_lookup/PublicRepair.v) · [Previously checked repair](../../hw-transfer-2026-11-30/public-slot/binder-transport/src/BinderTransport/PublicLookup.v)

The full-tree allocator costs 250 tower levels over its physical input. Opening a projected row costs at most 48 more. The public base contains 531 levels over `v`, so the sufficient input heights are 281 for a physical tree or 233 for projected membership. The uniform scope and lookup charges for the literal-clause entry fit separately under this base.

## First obligation at the public binder site

**The ordinary signed domain-child result alone does not close the affected variable.** For a change from `A` to `B`, the strict-child callback gives `D ⊢ B : U_g` and `D ⊢ A = B : U_g` in the next public checker `W`. The first missing site deduction for this replay is a compact original witness for that same signed edge at its actual grade. The projected clause theorem accepts a common `Q ≤ iterate 233 v` for the edge, `cj dn E` and the listed raw guards, including both suffix contexts and the label bound. The site must also identify this occurrence by the literal old clause and by the cell `(h,L,E,h)` in its valid common-suffix chart. [Strict-child interface and use](../../hw-transfer-2026-11-30/public-slot/src/PassProduct/DependentTop.v) · [Clause theorem](../../../../../theories/self_consistency/manuscript_step2/public_lookup/AtVariable.v)

Given these inputs, the variable step closes for every coded suffix length. It constructs `Y`, its actual destination lookup, both endpoint scopes, the signed comparison with the original `X`, and the typing at `X`, all needed at `W`. The 233-level inequality is a sufficient bound for this construction. A cheaper direct replay could discharge the same site obligation. The checked exclusion concerns the installed allocator's price when started at public width. [Public result](../../../../../theories/self_consistency/manuscript_step2/public_lookup/Receipt.v) · [Physical and projected prices](../../../../../theories/self_consistency/manuscript_step2/public_lookup/PublicRepair.v)

## Remaining source-tree obligation

A general source traversal must deliver the compact domain edge, destination formation and raw guards above, together with the structural chart for the occurrence, or provide another replay whose actual cost fits the adjacent slot. The ordinary strict-child result at a public slot supplies projected membership there. It gives no smaller representation by itself. The rechecked `ReturnedFormation.Window.adjacent_excluded` proves in EA that the installed allocator started at `wide b i` exceeds `wide b (Succ i)`. This bounds the use of that allocator. General right-context transport and the unconditional public Step 2 rule count remain open at the earlier boundary of 13/16. [Previous assessment](../../../STEP2-REASSESSMENT.md)

## Linux verification

Rocq 9.2 with OCaml 4.14.2 on `l2hab` rebuilt the eight new sources and twelve support sources. All 15 new assumption reports and 24 support reports closed. The final kernel invocation checked 125 libraries directly. Hashes for the other 4,435 loaded libraries matched earlier checked objects, and all dependency digests agreed. Both kernel context summaries matched the pristine upstream reference, including its inherited dependent functional extensionality axiom. The packaged run launched at 2026-11-30T05:21:29Z, returned at 2026-11-30T05:26:41Z, and was retrieved at 2026-11-30T05:26:46Z. Every acceptance stage exited 0. [Final receipt](receipt.json) · [Compiler, kernel, declarations and coverage logs](linux-evidence.tar.gz)

The earlier suffix and end-to-end repair audits remain available separately. All 15 original public-slot and 22 binder-transport manifest entries verified again. Intermediate development commands, failures and source versions are archived. [Suffix receipt](suffix-kernel.json) · [Repair receipt](repair-kernel.json) · [Development evidence](development.tar.gz)

Replay from this directory with `bash replay.sh` and access to the pinned November 29 worker caches. The driver verifies the source manifest, creates fresh local and remote directories, calls the existing worker checker and retrieves its evidence. [Replay script](replay.sh) · [Source manifest](sources.sha256)

## Restored worker artifacts

The handoff directory is an independent physical copy of the original evidence package. The source snapshot contains the 20 compiled modules from the worker directory named in the receipt. Their Rocq sources, compiled objects and globalization files were retrieved and matched against the worker's source inventory and kernel coverage. The original repository-level package retains its original manifest. [Worker modules](worker-modules.tar.gz) · [Restoration record](restoration.json) · [Original package](../../../../../verification/step2-parallel-continuation/public-lookup/README.md)
