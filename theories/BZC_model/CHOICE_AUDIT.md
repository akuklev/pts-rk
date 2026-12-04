# Choice audit — 20 October 2026

## Verdict

**The current model construction and soundness proof use Choice.** This is
not just an unused section parameter. There are explicit calls selecting
coding bijections, semantic witnesses, and elements of nonempty subsets.
No Choice-free soundness theorem has been established.

This does **not** prove that every model of PTS-rk needs Choice, or that
full Choice is the weakest sufficient assumption for this fixed envelope.
The existing target is BZC (which includes Choice), plus the specified
injection-gap GCH and a supplied hierarchy. The full internal reduction to
that theory remains unfinished.

The reference files below are unchanged from PR #1, revision `ffa7131`.
New deductions and this audit are confined to `PTSrkBZCModel`.

## Actual uses in the reference proof

| Use | Checked source path | What is selected |
|---|---|---|
| Cardinal classification | `CardinalClassification.bounded_cardinal_code` → `BoundedChoiceSequence.bounded_finite_countable_from_choice` → `CountableDichotomy.subset_choice_from_family_choice` | Elements of nonempty subsets, to construct a countably infinite injection in the infinite branch |
| Uniform product coding | `GlobalCodeChoice.global_selector_exists` → `subset_choice_from_family_choice`; `GlobalOperations.semantic_operations_exist` uses this selector | A code **and a bijection** from each nonempty set of eligible coding witnesses |
| Denotation families | `DenotationChoice.denotation_family_choice` → `BoundedChoice.bounded_relation_choice` → `subset_choice_from_family_choice` | A bounded denotation witness for each domain element |
| Related type/body witnesses | `LambdaRealization.typed_denotation_pair_choice` → `PairedChoice.paired_relation_choice` → `bounded_relation_choice` | Compatible type and body denotations together |

All these are ordinary **set-indexed** Choice uses. The global coding
selector is bounded by a fixed set built from `all_codes` and
`global_graph_bound H`; “global” here does not assert class Choice.

Supplying the coding selector `s` does not remove all other uses:
`GlobalOperations.semantic_product_typed` still calls
`global_code_witnesses_nonempty`, which uses cardinal classification with
`family_choice`. `ModelSoundness.original_typing_sound` also reaches the
denotation-family selection paths through realization and normalization.
Its `choice` and `selector` parameters have different roles.

Sources: [CountableDichotomy.v](../ZFC_model/CountableDichotomy.v),
[CardinalClassification.v](../ZFC_model/CardinalClassification.v),
[GlobalCodeChoice.v](../ZFC_model/GlobalCodeChoice.v),
[GlobalOperations.v](../ZFC_model/GlobalOperations.v),
[DenotationChoice.v](../ZFC_model/DenotationChoice.v),
[LambdaRealization.v](../ZFC_model/LambdaRealization.v),
[PairedChoice.v](../ZFC_model/PairedChoice.v),
[ModelSoundness.v](../ZFC_model/ModelSoundness.v).

## Actual use in the material deduction

The direct invocation is
`MaterialBoundedSelection.nonempty_subsets_have_choice`:

```coq
d_axiom Z.BZC n _ _ (Z.bzc_choice n)
```

It feeds `bounded_subset_selector_exists`, then
`MaterialSelectedGraphs.bounded_formula_choice`, then
`MaterialDenotationFamily.denotation_family_choice`. The latter still has
the **object-language** totality premise `totalF`; importing the native
soundness/agreement theorem does not prove that premise internally.

`MaterialZermelo.choice_statement_correct` already identifies the material
Choice sentence with the reference `family_choice` principle in Ens.
The `BZC` theory explicitly contains the Choice sentence. Consequently,
`Print Assumptions` reporting “Closed under the global context” does not
make a theorem `derives BZC ...` Choice-free: the permitted axioms are
encoded in its conclusion, not declared as global Rocq axioms.

## A checked strength test, not just a search for names

[ChoiceAudit.v](ChoiceAudit.v) proves, without assuming Choice:

```coq
subset_selectors_iff_family_choice :
  (forall X, exists c, subset_choice X c) <-> family_choice.
```

The reverse implication is new. For a set `A` of nonempty sets, obtain a
selector on the subsets of `Union A` and restrict its application graph to
`A`. Every member of `A` is a subset of `Union A`, so this is a family
choice function. The forward construction is the reference theorem.

This is an **Ens-level equivalence of explicit principles**, not a material
BZ derivation and not a proof that the model-specific restricted selector
implies full Choice. It shows that the unrestricted generic selector helper
cannot simply be relabelled as a theorem requiring no choice principle.

## What does not select arbitrary witnesses

The least-closure construction uses Power Set and bounded Separation.
The new `MaterialDenotationConstructors` leaf proofs use that construction,
typing/validity scope and bound deductions, and the original sort/variable
certificates. Their proof path does not invoke `bzc_choice`, subset-selector
existence, denotation-family choice, or native semantic soundness.
This is a source-dependency audit; these endpoints still have theory `BZC`.

[MaterialTuples.v](MaterialTuples.v) gives a stronger formal check for one
ingredient: `bounded_tuple_exists_without_axioms` is a deduction in
`fun _ _ => False`, the **empty set-axiom theory**, from an empty element
in `H`, ordered-pair closure of `H`, and the input bounds. Thus tuple/node
assembly itself needs no Choice. Existence and closure of the proposed
hierarchy are separate obligations, not consequences of that theorem.

Likewise, collecting an already total **unique** bounded relation is not
arbitrary witness selection: `MaterialGraphs.functional_graph_exists`
uses Cartesian bounds and bounded Separation. Its generic theorem retains
explicit totality and uniqueness premises.

The new [MaterialSortDenotation.v](MaterialSortDenotation.v) derives those
properties for the **literal original sort certificate**. Its bounded
totality theorem even has a deduction in the empty set-axiom theory, from
singleton closure of omega and totality of the numeral-tripling graph.
Uniqueness uses graph uniqueness, original pair injectivity and
Extensionality. No arbitrary denotation witness is selected.
[MaterialSortGraph.v](MaterialSortGraph.v) then constructs the exact domain
of sort codes in H and its functional value graph. These are bounded-
Separation constructions with proved certificate totality/uniqueness, not
an assumed denotation table. The typed-sort theorem constructs an actual
original denotation value from the original typing/validity certificates.

This is a concrete local replacement for arbitrary witness selection,
not a Choice-free model theorem. The numeral graph laws and singleton
closure were still premises at that checkpoint. Uniqueness of the leaf
certificate is not uniqueness of arbitrary denotation, and the material
graph/typed endpoints still have theory BZC. No native coherence or
soundness theorem supplies their internal deductions.

The next checkpoint constructs the least singleton domain and derives
bounded-predicate induction (`MaterialNumeralDomain`). It proves totality
of the ORIGINAL bounded iteration certificate from one-step totality
(`MaterialIterationTotality`). `MaterialNumeralTripling` constructs the
triple-successor function, Cartesian bound, powersets and recursive graph
with proved totality. The final theorem assumes only a seed in a supplied
singleton-closed ambient set; neither the numeral domain nor recursive
totality is a supplied premise. These material deductions use Power Set,
bounded Separation and the existing pair/graph laws, not Choice or native
soundness. The separate native `NumeralDomainAgreement` module checks the
original omega_codes interpretation and is not imported by these proofs.

The triple-successor step is unique. The RECURSIVE relation's uniqueness
still needs its internal separating-relation argument. It would be wrong
to apply functional_graph_exists to that relation before proving this
remaining premise. Existence of the ambient set with the required laws
still needs the internal hierarchy bridge. None of this removes the
previously identified Choice calls from full model soundness.

## Possible eliminations and remaining work

1. **Denotation witnesses:** internally prove totality and uniqueness at
   typed valid inputs, then collect their unique bounded graphs. The native
   coherence theorem cannot justify this refactoring by itself: it already
   depends on the soundness construction under audit. Avoid circularity.
2. **Coding bijections:** a canonical code would not by itself choose a
   canonical bijection. Supply a construction or prove a precisely local
   selector principle sufficient for all relevant coding fibers.
3. **Cardinal classification:** audit the finite/countable step and the
   separately supplied `cardinal_comparability`. Do not hide a choice
   principle in a replacement cardinal assumption. No material derivation
   of those bridges is provided here.
4. **GCH/hierarchy:** neither a stronger GCH convention nor a claim that
   `V_(omega+omega)` supplies Choice has been introduced. No implication
   removing Choice from the stated target is claimed.

Continue the internal binder/validity induction and the literal semantic
operation guards; then revisit which selector calls can be replaced by
unique bounded graphs. Evidence and exact remaining goals are recorded in
[STATE.md](../../docs/direct-r-handoff/STATE.md) and
[the numeral verification record](../../docs/direct-r-handoff/verification/bzc-numeral-domain-2026-10-20/COMMANDS.md).
