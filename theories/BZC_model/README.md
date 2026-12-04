# PTS-rk model in Bounded Zermelo — proof in progress

Library: `PTSrkBZCModel`. Reference: the set-model section of
[paper.tex](../../latex/paper.tex). Dependency: the pinned LGPL subset of
[rocq-archive/zfc](../../vendor/zfc/README.md).

This directory contains the bounded definitions and internal material BZC
deductions developed after [PR #1](https://github.com/TurtlePU/pts-rk/pull/1).
The reference model in [ZFC_model](../ZFC_model/README.md), library
`PTSrkModel`, is preserved exactly at that PR's committed revision
`ffa7131be99bcbef3f1a787fce23126c3d310811`. Its original material language,
BZC axioms and semantic definitions are imported here. New bounded formulas
and deductions belong only to `PTSrkBZCModel`; there is no dependency from
the frozen reference model back to this library.

## Current checked proof step

`MaterialNumeralDomain` constructs a least singleton-iteration domain inside
a supplied set H. It derives seed/successor laws, singleton closure and
induction for arbitrary **syntactically bounded** predicates. The induction
proof constructs the predicate subset by bounded Separation and proves its
closure; it does not add a native-natural-number induction axiom.

`MaterialIterationTotality` applies this induction to the ORIGINAL
`BoundedIteration.carrier_iteration_certificate`. Totality of the recursive
relation follows from totality of its one-step graph, not from a native
reference sequence or a recursive-totality premise.

`MaterialNumeralTripling` constructs the original triple-successor function,
the Cartesian bound and its powerset, and the bounded-recursion graph with
proved totality. `bounded_tripling_exists` also constructs the numeral
domain and its powerset. Its remaining premises are a seed in H and
singleton closure of H. For the intended numerals the seed is empty;
the generic material construction also works for other seeds.

`NumeralDomainAgreement` separately proves that, with empty seed and H
containing the reference omega_codes, the new domain certificate holds for
that ORIGINAL set and any accepted domain equals it. These are native Ens
agreement results, deliberately not dependencies of the internal deductions.

No new material proof path invokes Choice. Recursive-value uniqueness is
still open (one-step triple-successor uniqueness is proved). Internal
envelope/empty-seed bridges, variable lookup, semantic membership and binder
soundness also remain open; this is not whole-model BZC soundness.
Fresh combined-model compilation passes with 909 closed assumption reports;
the twelve-type public audit and recursive kernel check also pass. The core
inventory is unchanged, and the reference ZFC_model remains byte-identical
to PR #1. All 54 BZC modules have staged CI targets; this checkpoint does
not claim a full staged or remote CI run. Exact verification is recorded in the
[numeral-domain audit](../../docs/direct-r-handoff/verification/bzc-numeral-domain-2026-10-20/COMMANDS.md).

## Earlier sort-certificate step

`MaterialSortDenotation` constructs a bounded value satisfying the original
sort certificate from singleton closure of omega and numeral-tripling graph
totality. The certificate proof works even in the empty set-axiom theory.
It also derives certificate uniqueness from graph uniqueness and composes
the existence proof with the original typed/valid denotation constructor.
`typed_sort_denotation_exists` requires no supplied value or leaf witness.

`MaterialSortGraph` constructs the exact domain of sort codes in H, derives
the certificate relation's totality/uniqueness, and collects its functional
graph. Both domain and graph are bounded-Separation constructions; neither
is a supplied table. Its application law is exactly the original certificate.
These proofs do not invoke Choice. The new numeral-domain construction
supplies singleton closure and recursive totality from explicit envelope
guards; recursive uniqueness and those guards still require internal work.
Certificate uniqueness is not yet uniqueness of the entire denotation relation.

Fresh combined-model compilation passes with 890 closed assumption reports;
the ten-type audit and recursive kernel check also pass. The core inventory
is unchanged, with no new global axioms or unsafe checks. The reference
ZFC_model remains byte-identical to PR #1. Exact commands, failures and
results are in the [sort audit](../../docs/direct-r-handoff/verification/bzc-sort-totality-2026-10-20/COMMANDS.md).

## Earlier leaf-constructor step

`MaterialDenotationConstructors` derives the original sort/variable
denotation from its literal bounded leaf certificate. It constructs the
least relation, extracts scope and input bounds from the original typing
and validity certificates, and constructs the original judgment node.
Its final `typed_valid_leaf_from_closure` retains explicit Power H,
empty-element/pair-closure/omega-in-H guards and the semantic value bound.
It does not assume the node, a denotation table, or native soundness.
The sort-certificate step above discharges its value/leaf premises under
explicit numeral laws. Variable certificates, membership soundness, binder
cases and the material hierarchy/cardinal bridges remain open.

`MaterialTuples.bounded_tuple_exists_without_axioms` constructs arbitrary
finite original tuple codes in the empty set-axiom theory from the stated
closure/input guards. No Choice is used for this construction.

The [Choice audit](CHOICE_AUDIT.md) identifies actual Choice calls in both
native soundness and material witness selection. `ChoiceAudit` proves the
unrestricted subset-selector principle equivalent to `family_choice` in
Ens. This is not a material BZ deduction or a proof that every possible
PTS-rk model requires Choice. The present construction is not Choice-free.

The earlier leaf checkpoint passed fresh combined-model compilation with
880 closed assumption reports, an eight-type audit and recursive kernel
checking. Exact evidence is in the [leaf audit](../../docs/direct-r-handoff/verification/bzc-denotation-leaves-choice-2026-10-20/COMMANDS.md).

## Earlier typing-bound step

`MaterialTypingBounds.typing_input_bounds` constructs an internal BZC
deduction from the literal original typing certificate and `Q = Power H`:

```text
Typing(a, G, t, T) -> a in omega /\ G in H /\ t in H /\ T in H.
```

It uses the certificate's fixed-point law and internally proved node
injectivity. `validity_extension_bounded` combines those bounds with the
existing scope lemmas, deriving the declaration's H-bound instead of
assuming it separately. The original denotation, decoded-membership and
child/code bounds remain explicit. The next obligation is internal
typed-family totality, including derivation of these remaining guards;
whole-model soundness in material BZC remains open.

On 20 October 2026, a fresh build of both model audits passed with 869 closed
source-level assumption reports. A separate public-type audit passed with
five closed reports. Recursive kernel checking of the original
model and new bounds passed as well, and the independent core assumption
inventory is unchanged. Exact commands, versions and raw evidence are in
[the verification directory](../../docs/direct-r-handoff/verification/bzc-separation-2026-10-20/COMMANDS.md).

## Reference-model soundness and explicit parameters

`ModelSoundness.original_typing_sound` proves realization for every ORIGINAL
`Typing.typ` derivation in a well-formed context and every original valid
valuation. Its premises do not assume semantic conversion, coherence,
certificate totality, or normalization.

The set-theoretic parameters remain explicit:

- A transitive set W containing omega_codes and a supplied tower envelope H.
- Classical excluded middle, cardinal comparability, the infinite powerset
  gap (the GCH consequence used here), and ordinary set-indexed family choice.
- A global selector satisfying its witness-selection specification. The
  model-existence theorem constructs such a selector from family choice.

`original_membership_sound` handles arbitrary original denotation witnesses;
`RankedNormalization.original_typed_conversion_values` proves equality of their
actual values for typed beta-convertible terms. `sound_nontrivial_model_exists` combines soundness with
an empty interpretation of Bottom. These results concern the original
annotated syntax, denotation, and validity, not a replacement typing relation.

## Foundation-strength boundary — still open

The present Ens construction and soundness proof are not yet a formal
interpretation inside material BZC. Read [BZC_AUDIT.md](BZC_AUDIT.md) for the
precise GCH convention, rank bounds, relative-model obstruction, and next goal,
and [FOUNDATIONS.md](FOUNDATIONS.md) for the development history.

For this collected set-sized construction, BZC plus injection-gap GCH alone
does not guarantee the supplied envelope. Supplying the actual
V_(omega+omega) provides the required bounds, including finite powersets
above that envelope for global data. No additional collected hierarchy above
it has been identified as necessary. This mathematical audit is not a
completed Rocq derivation of the model in the weaker theory.

Native same-value agreement of the bounded denotation least relation is now
proved on original typed valid inputs. Bounded semantic validity and actual
formula-defined denotation family choice are now certified as well. The next
obligations include internal typed-family totality, soundness/normalization and material
cardinal-comparison/GCH/hierarchy bridges. Native arbitrary-predicate separation is not certified merely by
bounding its output. Closed `Print Assumptions` reports for parameterized Ens
theorems do not discharge these internal obligations.

`BoundedClosure` now supplies the checked generic method for the denotation
step: positive rules compile into bounded formulas, and least closure,
minimality, a fixed point and bounded induction follow from Power Set and
bounded Separation alone in an arbitrary membership structure. The
candidate-existence formula also has an actual material BZC derivation.
`GraphDenotation` proves same-value agreement between original typed
denotation and a relation with set-graph family witnesses. `DenotationCoding`
faithfully codes the original annotated terms, contexts, valuations and
judgments, bounding all typed valid judgments by H itself. Its tuple and
candidate-membership predicates have bounded-formula certificates.
`BoundedDenotationFamily` certifies the actual universal recursive premise
under a binder, with only positive occurrences of candidate judgments.
`BoundedSemanticProduct` certifies the actual dependent-function set used by
the semantic product, including its decoded fibers and function laws.
`BoundedSemanticOperations` certifies the original selected product code and
bijection, lambda encoding, and total application on arbitrary inputs. Its
lambda/application formulas quantify and certify their selector witnesses
internally; the correctness theorems retain explicit model and family bounds.
`BoundedSyntax` certifies all annotated constructor shapes, context/valuation
extension, scope successor and uniform valuation lookup. Its lookup uses
bounded recursion over a formula-defined tail graph, not an assumed table.
`BoundedDenotationLeaves` assembles the sort/variable branches, excludes other
constructors and proves agreement with original denotation, including equality
closure. These branches need no cardinal, Choice or soundness assumption;
variable lookup uses the supplied hierarchy and valuation bounds.
`BoundedWeakening` defines index and annotated-term weakening by positive
least closures and proves agreement with original `Syntax.rename`, `shift`
and `Context.wr` for every cutoff and term. Its bounded formula quantifies
and certifies both auxiliary relations inside Power H; no operation table
is assumed. Both candidate-existence separation instances are derived in
the material BZC deduction system.
`BoundedContextLookup` certifies original `Context.index`, including the shift
at every context extension. `BoundedSubstitution` certifies original `push`,
`subst_at` and `subst`, retaining binder lifting and annotations. Their formulas
quantify/certify every auxiliary least relation, rather than assuming a table.
`BoundedReduction` gives exact one-step beta reduction and reconstructs native
successors even when the accepted output is an arbitrary set. `BoundedConversion`
uses counted forward paths, then the original common-reduct characterization,
to certify original `DefEq.def_equiv` for all original term pairs. Every
intermediate term in its soundness argument is reconstructed at the original
scope; malformed codes are not justified by assuming a conversion table.
These agreement theorems need no Choice, GCH or original soundness premise;
completeness uses the supplied hierarchy to bound codes. Candidate-existence
separation instances also have material BZC derivations.
`BoundedScoping` now reconstructs original `Term nat n`, `Ctx nat n` and
H-valued `Fin n -> Ens` valuations from arbitrary accepted set codes. A finite
depth counter makes term soundness an ordinary induction; contexts and tuples
use their lengths. All annotated constructors and all scopes are covered.
Its final formulas quantify/certify the auxiliary least closures internally;
no native syntax/context table, normalization bound or class choice is assumed.
Soundness needs no hierarchy premise; completeness uses the supplied envelope.
All three candidate-existence instances have material BZC derivations.
`BoundedTypingRules` and `BoundedTyping` certify all six original `Typing.typ`
rules at `RankSorts`, including `max (S a) b`, annotated substitution and
conversion. A finite height counter supports reconstruction of native
derivations from arbitrary accepted codes; completeness covers every original
derivation. The final formula certifies its own least relation inside Power H.
`BoundedWellFormed` similarly characterizes inhabitation of original
`Preservation.wf`, using context length and the full typing certificate.
Their two candidate-existence instances are material BZC deductions; agreement
uses only supplied hierarchy bounds, not original soundness, Choice or GCH.
`BoundedDenotationRanks` certifies the semantic operations' uniform family-rank
condition by bounded quantification over rank and universe codes, using the
actual bounded universe/decoder graphs. No native family predicate is a
formula parameter.
`BoundedDenotationGuards` composes uniform ranks with the original selected
product/lambda/application certificates. `BoundedDenotationRules` assembles
all five branches into one positive bounded operator with full scoped-syntax
and original typing guards. One-step equivalence holds for arbitrary candidate
relations. The final bounded judgment formula certifies the least relation
inside Power H; closure/minimality and formula-to-membership equivalence are
unconditional. Its candidate-existence instance has a material BZC deduction.
`BoundedDenotationSoundness` proves that membership in the least relation
yields original denotation on original syntax and H-valued valuations. It
reconstructs the original typing witnesses needed inside lambda/application,
without a typing/soundness premise for the input term. Its native comparison
subset is an Ens proof device, not a bounded material construction.
`BoundedDenotation` proves completeness on all original typed valid inputs
by induction on graph denotation, using ambient soundness for ranks/bounds.
`original_denotation_formula_correct` equates the actual bounded formula
with original denotation at the SAME value. `bounded_original_typing_sound`
packages the ambient soundness theorem with these bounded-formula witnesses;
it still has native validity and explicit model premises. Neither native
agreement nor these wrappers supplies internal material BZC soundness.
`BoundedDenotationInterface` supplies composable raw-field denotation and
decoded-membership formulas. `BoundedSemanticValidity` defines validity by a
positive bounded least closure and proves equivalence with original
`valid_valuation` on original well-formed contexts. Soundness reconstructs
arbitrary accepted context/valuation codes without assuming well-formedness.
Its candidate-existence instance is a material bounded-Separation deduction.
`BoundedDenotationChoice` instantiates formula-defined selection with actual
denotation under a binder. Both candidate fibers and the selected graph have
bounded formulas; product and lambda realization use these selected graphs.
Lambda membership compatibility is derived from established native soundness,
not assumed. These later agreement results do not replace the earlier native
soundness proof or constitute its internal BZC translation.

`MaterialLogic` and `MaterialBoundedSelection` now construct actual proofs
in the independent material calculus, not merely Ens agreement. From BZC,
they derive existence of a selector on nonempty subsets, bounded fiber
existence, and fiber uniqueness from Extensionality. The selected relation
has a syntactically bounded predicate with internal totality, value-correctness
and uniqueness proofs; its selected-output subset exists by bounded
Separation. No GCH or hierarchy premise is needed for these deductions.
`MaterialPairs` now internally proves existence, injectivity, uniqueness and
application/membership laws for the ORIGINAL ordered pair `{{x},{empty,{y}}}`.
`MaterialCartesian` bounds pairs over arbitrary sets and derives exact
Cartesian-product existence and its application law. The bound uses a fixed
finite Power Set/Pairing/Union construction, not Replacement, transitivity
of the input sets, GCH or a supplied hierarchy. Bounded Separation removes
the bound from the final product membership characterization.

`MaterialGraphs` now constructs arbitrary syntactically bounded relation
graphs by bounded Separation and proves their exact original application
law. For total uniquely valued relations it derives the existing bounded
no-junk/total/unique formulas and a graph satisfying all three. These are
actual material deductions, not native agreement proofs.
`MaterialApplication` internally relates the ORIGINAL union-valued
`applyValueF` to an actual inhabited unique lookup value. Its graph
specialization derives the value bound and uniqueness from the graph laws.
Neither module uses Choice, GCH, hierarchy assumptions or native correctness
to obtain these deductions.

`MaterialValueBounds` derives the ORIGINAL three-union value bound, directly
from the pair witnesses and Union. `MaterialSelectionValue` internally
identifies actual selector application with the original union-valued
`applyValueF` on inhabited fibers. `MaterialSelectedGraphs` relates this to
the LITERAL `BoundedFormulaSelection.selection_certificate`, derives its
totality/uniqueness, and collects its actual function graph. Its
`bounded_formula_choice` constructs a function satisfying any total bounded
source relation: the selector, its bound, the graph and its uniqueness are
derived, not supplied premises. The function laws use the existing bounded
no-junk/total/unique formulas. These deductions need material Choice but no
GCH or supplied hierarchy. The inhabited-fiber restriction is essential
because the old union-valued application is empty at an empty fiber.

`MaterialClosure` now derives monotonicity for the EXISTING positive rule
syntax, least-set existence/minimality/closedness and its exact fixed-point
law inside the original material calculus. `MaterialClosureInduction` derives
bounded subset-invariant induction: the bounded property's exact subset of
the ambient set must itself be proved closed under the operator. This is an
explicit remaining proof obligation in applications, not an assumed soundness
or induction theorem. `MaterialModelClosure` connects these laws to the
LITERAL existing `BoundedWeakening.least_setF` certificate and constructs
the denotation and validity relation witnesses inside `Power H`, with their
fixed-point laws. These are actual `derives BZC` proofs using Power Set and
bounded Separation, not native agreement, semantic completeness or Choice.

`MaterialNodes` proves injectivity and existence for the original triple
codes internally. `MaterialSemanticValidity` derives the original validity
formula's input bounds and both scope guards. `MaterialValidityConstructors`
constructs its empty and extension cases using the actual least certificate.
The extension law retains the original declaration-denotation and decoded-
membership premises, with explicit scope/node bounds. These premises are
not yet derived throughout the internal typing/soundness induction.

`MaterialDenotationFamily` now instantiates internal choice with the literal
original `BoundedDenotationChoice.family_formula`. Pair uniqueness and
equality substitution relate its internal valuation witness to the original
extended valuation. Selected graph lookups yield denotation at that valuation;
each domain element has a bounded selected denotation witness. The theorem's
object-language family-totality premise remains explicit and unproved on
arbitrary typed valid inputs; no native soundness bridge is used.

`MaterialValuationScoping` derives the original valuation-scope extension
internally from the parent's least certificate, including a version extracting
the parent's scope and bounds from original validity. It retains child ambient
bounds and membership of the new pair code in H. This discharges one guard,
not typed-family totality or the hierarchy bridge.

`MaterialContextScoping` derives original context-scope extension and combines
it with valuation extension. Its `validity_extension_scoped` supplies both
child-scope certificates internally instead of assuming them. Original
declaration term scope, denotation, decoded membership and child/code bounds
remain explicit. Extracting declaration scope from the original typing
certificate was the next internal bridge; native typing agreement is not it.

`MaterialTypingScopes` now derives context/term/type scopes from the literal
original `BoundedTyping.typing_formula`, using its fixed-point certificate,
internally proved typing-node injectivity and equality substitution. Its
`validity_extension_typed` consumes original typing and validity certificates
and derives declaration scope and both child scopes. Semantic premises and
child/code bounds remain explicit. `MaterialTypingBounds` additionally derives
the original typing-input bounds and removes the separate declaration-H-bound
premise of validity extension. Continue the internal totality/validity
induction; model reduction is not done.

Next prove the remaining specific invariants, derive internal family totality and transport
validity as part of soundness induction. Native agreement and ambient
soundness cannot supply those material proofs. Whole-model material
soundness/normalization and cardinal/GCH/hierarchy bridges remain open.

## Module map

| Group | Modules and purpose |
| --- | --- |
| Set operations and codes | `SetFunctions`, `SetApplication`, `CodeUniverses`, `SetBijections`, `CodedFunctions`, and product/cardinal modules construct actual functions, code universes, and ranked product witnesses |
| Supplied hierarchy | `HierarchyBounds`, `SuppliedHierarchy`, `CodeHierarchyBounds` bound the same construction inside a supplied envelope |
| Bounded constructions | `BoundedFormulas`, `BoundedGraphs`, `BoundedIteration`, `BoundedRecursion`, decoder and selection modules certify specific bounded predicates and agreement with existing operations |
| Material logic | `MaterialSetTheory` defines independent first-order syntax/deduction; `MaterialZermelo` gives the BZC axioms and proves their Ens satisfaction under explicit logic/choice |
| Internal bounded selection | `MaterialLogic` derives proof rules; `MaterialBoundedSelection` derives selector/fiber existence and bounded predicate totality, correctness and uniqueness in material BZC |
| Internal pairs and products | `MaterialPairs` proves the original pair laws; `MaterialCartesian` derives uniform pair bounds and exact Cartesian products in material BZC, with no hierarchy premise |
| Internal graphs and application | `MaterialGraphs` derives arbitrary bounded graph existence/application and original bounded function laws; `MaterialApplication` internally bridges inhabited unique graph lookup and the existing union-valued `applyValueF` |
| Original selected graphs | `MaterialValueBounds` derives the original three-union bound; `MaterialSelectionValue` bridges inhabited selector application; `MaterialSelectedGraphs` proves the literal original certificate's graph laws and bounded-formula choice in material BZC |
| Internal denotation-family choice | `MaterialDenotationFamily` instantiates that choice with the existing family formula and derives bounded selected denotation witnesses at original paired valuations; typed-family totality remains explicit and open |
| Internal scope extension | `MaterialValuationScoping` and `MaterialContextScoping` derive original child scopes and compose them with validity extension; declaration scoping, semantic premises and child/code bounds remain explicit |
| Internal typing scopes | `MaterialTypingScopes` extracts scope guards from the original typing certificate and supplies declaration scoping to validity extension; semantic premises and child/code bounds remain explicit |
| Internal typing bounds | `MaterialTypingBounds` extracts original typing-input bounds and derives the declaration-H-bound in validity extension |
| Bounded positive closure | `BoundedClosure` certifies the positive rule compiler and proves least closure, fixed point, and bounded induction from Power Set and bounded Separation, independently of Ens |
| Internal positive closure | `MaterialClosure` derives least-closure laws in the original material calculus; `MaterialClosureInduction` gives bounded subset-invariant induction; `MaterialModelClosure` derives the literal denotation/validity certificates and fixed points inside `Power H` |
| Denotation foundation bridge | `GraphDenotation` proves local-graph agreement; `DenotationCoding` gives faithful H-bounded judgments; `BoundedDenotationFamily` certifies the universal recursive binder premise; `BoundedSemanticProduct` and `BoundedSemanticOperations` certify the original function set and selected semantic values |
| Syntax and denotation leaves | `BoundedSyntax` certifies annotated constructor shapes and uniform bounded valuation lookup; `BoundedDenotationLeaves` certifies the actual sort/variable cases, including wrong-constructor exclusion |
| Original syntax operations | `BoundedWeakening`, `BoundedContextLookup` and `BoundedSubstitution` certify original annotated weakening, context lookup and substitution at every scope/cutoff |
| Original reduction and conversion | `BoundedReduction` reconstructs native one-step successors; `BoundedConversion` certifies counted forward paths and original beta-equivalence via a common reduct |
| Original scoped codes | `BoundedScoping` recognizes original terms, contexts and H-valued valuation tuples, reconstructing native witnesses from arbitrary accepted sets |
| Original derivations | `BoundedTypingRules`, `BoundedTyping` and `BoundedWellFormed` certify all six original typing rules and context well-formedness, reconstructing native witnesses from arbitrary accepted codes |
| Uniform semantic ranks | `BoundedDenotationRanks` certifies uniform domain/family rank bounds with bounded rank/universe quantifiers and the original bounded decoder |
| Complete bounded denotation operator | `BoundedDenotationGuards` composes ranks and actual semantic operations; `BoundedDenotationRules` proves arbitrary-candidate one-step equivalence and certifies the positive least relation |
| Native least-relation agreement | `BoundedDenotationSoundness` proves soundness on H-valued valuations; `BoundedDenotation` proves completeness and same-value bounded-formula iff original denotation on typed valid inputs, not material BZC soundness |
| Semantic validity and selection | `BoundedDenotationInterface` composes judgment fields; `BoundedSemanticValidity` certifies original validity; `BoundedDenotationChoice` constructs formula-defined witness graphs and uses them in product/lambda realization |
| Original semantics | `Denotation`, `InterpretedContexts`, `GlobalOperations`, and rule/choice/transport modules retain original typing witnesses and values |
| Normalization bridge | `NeutralCutRank`, `RankedDenotation`, `RankedTransport`, `RankedSubstitution`, `RankedRootBeta`, `RankedHereditary`, `RankedNormalization` establish actual-value-preserving normalization and semantic conversion |
| Final theorems | `ModelSoundness` discharges the conversion premise of `RealizationInduction` and exports original typing soundness, coherence, membership, and nontrivial model existence |

The `Canonical*` and `TypedEquality*` modules retain useful auxiliary
certificates and restricted lemmas. Their local hypotheses are not extra
hypotheses of the final original-typing theorem. Historical descriptions of
open conversion/soundness in old handoff entries are superseded by
`ModelSoundness`; the material foundation reduction is not.

## Build, imports, and assumptions

From the repository root in the [pinned environment](../../docs/DirectR-CI.md):

```sh
dune build theories/ZFC_model/ModelSoundness.vo
dune build @theories/BZC_model/audit
```

The BZC audit compiles the moved bounded-definition and material-deduction
modules, including `MaterialTypingBounds`, `MaterialTuples`,
`MaterialDenotationConstructors`, `MaterialSortDenotation`, `MaterialSortGraph`,
`MaterialNumeralDomain`, `MaterialIterationTotality`, `MaterialNumeralTripling`,
`NumeralDomainAgreement` and `ChoiceAudit`, with source-level assumption
reports. The reference model has its separate `@theories/ZFC_model/audit`.
For a fresh audit, use a new absolute
`--build-dir`; an incremental successful build can reuse cached output.

```coq
From PTSrkModel Require Import ModelSoundness RankedNormalization.
From PTSrkBZCModel Require Import MaterialTypingBounds.
Check ModelSoundness.original_typing_sound.
Check ModelSoundness.original_membership_sound.
Check RankedNormalization.original_typed_conversion_values.
Check ModelSoundness.sound_nontrivial_model_exists.
Print Assumptions ModelSoundness.original_typing_sound.
Print Assumptions ModelSoundness.sound_nontrivial_model_exists.
Check MaterialTypingBounds.typing_input_bounds.
Check MaterialTypingBounds.validity_extension_bounded.
Print Assumptions MaterialTypingBounds.validity_extension_bounded.
```

The [live state](../../docs/direct-r-handoff/STATE.md) records exact commands,
versions, theorem types, logs, and the next proof obligation. This directory's
modules use the separate `PTSrkBZCModel` namespace; the imported reference
model retains `PTSrkModel`.
