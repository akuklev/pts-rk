# Depth of generated original formations

The library is `ManuscriptFormationDepth` in [the assigned source directory](../../../../../theories/self_consistency/manuscript_step2/source_coherence/formation_depth). The input number in the bounds is `ArithmeticTreeCodes.encode` of the quoted original tree, the number used by the original `Tree` row. A bound on this number would be a different statement from a bound on the submitted binary proof number.

## Witnesses and their cost

| Declaration | Input | Output |
| --- | --- | --- |
| `Lookup.into` | Original well-formedness witnesses for two contexts and a lookup-preserving renaming between them | A formation of the renamed declaration. Its depth is at most the sum of the two well-formedness depths. |
| `Lookup.select` | A well-formed context and any index | An original formation in that context, at depth at most twice the well-formedness depth. |
| `Cut.ty`, `Cut.eq` | Original argument and original typing or equality under its binder | A cut witness at depth at most `hw(ctx_of arg) + (1 + ht arg) * depth(body)`. |
| `Change.move_t`, `Change.move_e` | The destination well-formedness witness, the reverse domain equality, and a proof under a possibly dependent suffix | An original witness at depth at most `hw(destination) + (1 + he(reverse)) * depth(body)`. |
| `Chosen.regular` | Original typing proof `p` | A classifier formation with `ht(proof f) ≤ encode(quote_typing p)`. |
| `Chosen.ends` | Original equality proof `e` | Both endpoint typings and a formation of their common classifier. Each height is at most `encode(quote_equality e)`. |

The mutually recursive construction handles the six typing and eight equality clauses. The weighted structural replay also handles the two context clauses. Height counts a context leaf as one and each parent as one plus its largest child height. For conversion it counts the equality child as well as the typing child. A sort index contributes no levels. The source of the replay is the [weighted cut and binder-change archive](../../hw-transfer-2026-11-30/public-slot/binder-transport/src).

Lookup carries the destination context unchanged while composing the embedding across its dependent suffix. At the declaration it renames its original proof once. Product formation inversion uses the selected formation through any outer conversions. In the application case the output is a real cut of the argument into that codomain. In the lambda equality case both the codomain and the body cross the changed binder and the final typing includes the product conversion.

For maximum immediate physical premise code `m`, the local depth allowance is `m + (2 + m) * m + 16`. The quoted parent pays at least `(4 + m)^4` by its rule and judgment pairs. This comparison accounts for local synthesis even when the new physical proof number exceeds the original parent.

## EA depth rows and the external formation parameter

`Quoted.certificate` writes the actual quoted context, typing or equality proof at its measured height in an arbitrary receiving `ManuscriptFormationHeight.Depth` model. A common field bound `b` must cover the generated physical proof and the numerical height. The receiver needs `Workspace.price b`, or 256 fixed tower stages. The original constructors and the height instructions use the same physical child codes.

`Padding.lower` is an object-EA lower bound. Start with the original closed typing of sort zero at sort zero. Apply ordinary conversion by the reflexivity of that same typing `n` times. In any depth model, a row for this exact proof at height `h` implies `numeral n ≤ h`. The judgment and the unrelated input typing stay fixed. Consequently a scheduler quantifying over an independently supplied formation needs a budget for that formation, or can choose its own formation. The same issue applies to an arbitrary consumer-supplied contractum typing in `beta_tags`.

`Chosen` produces proof-relevant native witnesses. The quotation bridge accepts those chosen witnesses as Rocq data. A uniform construction starting with only an unknown object-EA original Tree row still needs internal cut, binder-change and declaration-renaming replay with output depth provenance.

## Calling the scheduler interfaces

* `Recurrence.two G j r ps i k p q a b` takes `nth_error ps i = Some p`, `nth_error ps k = Some q`, and deductions of `a ≤ p` and `b ≤ q`. It returns the EA deduction of `a + (2 + a) * b + 16 ≤ pair j (pair r (codes ps))`. The indices can coincide. It uses only list membership and the two component bounds. `Margin.parent` also gives `(32+x)^4 ≤ parent` for one paid child.
* `Generated.regular p` returns the chosen formation with `Receipt.below (proof f) (quote_typing p)`. `Generated.ends e` returns three such receipts against `quote_equality e`. `Receipt.lookup w i` uses the actual original variable proof with context child `w` as its sponsor.
* For a returned proof `q` with sponsor `c`, `Receipt.below q c` contains the native original checker acceptance of `quote_typing q` and a deduction in any funded EA receiver. The deduction gives both `Depth.tree V H (literal (quote_typing q)) (numeral (ht q))` and `numeral (ht q) ≤ literal c`. The required width is `Workspace.price (literal (quote_typing q) + numeral (ht q))`. This width depends on the output code. Only the height comparison is against the physical input.
* `Generated.application op arg` exposes the operator formation, its domain and codomain formations, and the original argument cut into that codomain. Each comes with a receipt against the same original application proof. The packet also contains the literal native identity `single (tag (proof codomain)) (tag arg) = tag result`. This specializes `Substitution.beta_tags` to the chosen contractum.

## Open EA source sites

`FromChild.from_child` covers original rule 1 (extend a well-formed context using a real domain formation) and original rule 2 (form any sort at the destination from its real well-formedness proof). It takes an original source table at `W`, an original receiver at `Q ≥ price W`, a depth receiver at `V ≥ price (price W)`, the selected original rule's raw guards in the source, and the one source `Tree[p;premise]`. It produces the original receiver's `Tree[root;subject]` and `Depth.tree V H root (Succ p)` together. It derives all register bounds from those source rows. `Original.from_tree` supplies the child's height in the receiving table. `FromChild.sponsored` proves `Succ p ≤ pair j (pair r (codes (p :: rest)))` in EA. Therefore the result can be charged to any enclosing original site with that first child. For a caller with a better existing height `h`, `Symbolic.construct` preserves it as `Succ h`.

The five extension guards are the source length code, context, scoped declaration, grade code, and successor length code. The three sort guards are the source length code, context, and sort index code. The full argument order and both conclusions are in [FromChild.v](../../../../../theories/self_consistency/manuscript_step2/source_coherence/formation_depth/FromChild.v).

`Replay.thinning`, `Replay.cut` and `Replay.binder` return the original typed output, native checker acceptance, its EA depth row, and its EA comparison with the explicit replay bound in the table above. `Replay.binder` takes an arbitrary dependent suffix. These three entry points take native original derivations.

## Verification

All 17 library sources were compiled locally with the pinned Rocq compiler against existing dependencies. The 23 transitive assumption reports were closed. [The receipt](result.json) contains module digests, complete compiler commands, timestamps, outcomes and the parent height-object digests. [The raw logs](logs.tar.gz) contain the individual compile reports. The single-job registered Dune build passed in the shared receiving cache in 50 seconds after two occupied-cache attempts. The check was incremental. A separate recursive cold kernel audit was deferred at the parent’s request.
