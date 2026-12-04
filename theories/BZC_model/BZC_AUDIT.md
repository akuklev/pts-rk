# Foundation audit of the existing sound model — 2026-10-15

The continuing audit and material proofs now live in `theories/BZC_model`
under `PTSrkBZCModel`. The reference `theories/ZFC_model` directory and
`PTSrkModel` library remain exactly as committed in PR #1 at ffa7131.
Historical verification paths below describe the layout used at that time.

The subsequent 20 October checkpoint adds internal leaf-denotation
constructors and original bounded tuple construction. Typing/validity now
supplies the leaf input scopes/bounds, and closure of H supplies the judgment
node; leaf-certificate/value and hierarchy guards remain explicit. See
[CHOICE_AUDIT.md](CHOICE_AUDIT.md) for the separate finding that the current
construction does use Choice. Its unrestricted selector helper is proved
equivalent to family_choice in Ens, not eliminated from material soundness.

The next checkpoint derives literal sort-certificate totality/uniqueness
from explicit numeral-tripling graph and singleton-closure laws, constructs
a typed sort denotation value, and collects the sort domain/value graph
by bounded Separation (MaterialSortDenotation and MaterialSortGraph).
It does not invoke Choice or native soundness. Its explicit global-data
laws are addressed in the following checkpoint. Variable lookup,
membership/binder soundness and full material reduction remain open;
leaf uniqueness does not establish general coherence.

MaterialNumeralDomain subsequently constructs the least singleton domain
and its bounded-predicate induction rule. MaterialIterationTotality uses
that rule for the ORIGINAL iteration certificate; MaterialNumeralTripling
constructs the actual triple-successor function, Cartesian/powerset bounds,
domain and recursive graph with proved totality. The remaining premises
are a seed in a supplied singleton-closed ambient set. Its internal
hierarchy/empty-seed instantiation, recursive uniqueness and the remaining
semantic cases are still open. NumeralDomainAgreement separately checks
agreement with the reference omega_codes; it is not used by the material
deductions. These new constructions do not invoke Choice.

On 20 October 2026, `MaterialTypingBounds` derives original typing-input
bounds inside the material calculus from the same final least certificate.
Its `validity_extension_bounded` derives the declaration's H-bound in
addition to the already derived scopes. Semantic premises, child/code bounds,
internal family totality and the whole-model reduction remain open. Both
model audits pass a fresh build (869 closed reports); the explicit public
type audit passes with five closed reports. See the
[current evidence](../../docs/direct-r-handoff/verification/bzc-separation-2026-10-20/COMMANDS.md).

This is a source and mathematical audit with checked bounded-construction
lemmas, not a Rocq theorem deriving the whole model in material BZC. The
original semantic soundness theorem is proved. Its reduction to BZC remains
a distinct, unfinished formalization.

## Verdict and the meaning of GCH

The supplied-hierarchy version has the required set bounds in BZC + GCH +
existence of V_(omega+omega). No need for Replacement or an additional
V_(omega+omega+omega) has been identified. Finishing the reduction also
requires a bounded definition of denotation and a translation of the proof;
the current native Ens proof does not supply those automatically.

BZC + GCH alone does not guarantee the collected envelope used by THIS
set-sized construction. This negative conclusion concerns the injection-gap
form of GCH used in CardinalClassification.v. It does not rule out a class
interpretation of PTS-rk, a different coding, or a different axiom called GCH
that already includes stronger set-existence assertions.

The convention for BZC is classical first-order set theory with
Extensionality, Empty Set, Pairing, Union, Power Set, von Neumann Infinity,
Foundation, bounded Separation, and ordinary set-indexed Choice. The actual
formulas are in MaterialZermelo.v. This agrees with the convention in
[Shulman's talk, slide 7](https://home.sandiego.edu/~shulman/papers/uqsatalk.pdf).

Write A <= B for existence of a set-graph injection and A ~ B for a
bijection. The GCH consequence actually consumed by the construction is:

    omega <= K, K <= X, X <= Power K
      ==> X <= K or Power K <= X.

Together with cardinal comparability and Schroeder--Bernstein this says
that no cardinal lies strictly between an infinite K and Power K. Ordinary
Choice supplies comparison using well-order relations; collapse of every
well-order to a von Neumann ordinal is unnecessary. A formal derivation of
this comparison in the repository's BZC deduction system is still missing.

In weak theories, do not silently replace this GCH statement by a statement
asserting that every set has an initial-ordinal cardinal and that all
successor initial ordinals exist. Those existence assertions are not part
of the definition above. The failure of ordinal representatives in Zermelo
set theory is explained in
[Panagiotopoulos, Theory of Sets, section 13](https://www.mat.univie.ac.at/~panagiotopoulos/SetTheoryI.pdf).

## Why the extra collection does real work

This argument is in an ambient ZFC + GCH metatheory; it is a relative-model
argument, not a new theorem already checked in Rocq.

Let lambda = omega+omega and M = V_lambda. The membership structure M
satisfies Zermelo set theory, Choice and Foundation, hence BZC. The standard
rank-initial-model argument is also described in
[Theory of Sets, Exercise 4 and Corollary 5](https://www.mat.univie.ac.at/~panagiotopoulos/SetTheoryI.pdf).
The following extension to the precise GCH convention is an audit argument:
for A,B in M, all their subsets and all set graphs between them have ranks
below lambda. Their powersets and injection/bijection witnesses are thus
the same internally and externally. Ambient no-intermediate-cardinal GCH
therefore holds in M too.

The existing singleton-numeral omega_codes has rank omega. Consequently

    rank(carrier n) = rank(Power^n omega_codes) = omega+n.

SuppliedHierarchy.envelope_carrier proves that every carrier n is a MEMBER
of any supplied envelope H. Such an H has rank at least
sup_n(omega+n+1) = lambda, so H cannot be a member of M. In particular M
satisfies the specified BZC + GCH but lacks the envelope needed to
instantiate the present sound_model_exists theorem. The global decoder,
whose values include every carrier n, has the same collection obstruction.

Thus one cannot justify this construction merely by observing that each
fixed finite powerset iterate exists. This argument does not show that
existence of the full V_lambda is the weakest possible extra axiom. A
suitable collected powerset envelope is the actual parameter in the code.

## What supplying V_(omega+omega) buys

Take W = V_omega and H = V_(omega+omega). Then W is transitive, contains
omega_codes, and H is the union of the finite powerset iterates of W.
These are exactly the three supplied-hierarchy premises of ModelSoundness.
The hierarchy-existence statement must assert the actual hierarchy, not
just the existence of the ordinal omega+omega or of each individual level.

The existing checked bounds cover the following operations uniformly:

- Code universes U n are countable subsets of omega_codes. Finite carriers,
  carrier n, and every decoding at rank n occur in H.
- The actual ordered-pair encoding costs three finite powerset levels;
  graphs and dependent products cost finitely many more. The bounds are
  uniform formulas in the rank index, not finite example tests.
- The full decoder is bounded by Power H. The bounded decoder agrees with
  the original all_decoding_graph for every code.
- Put F = Power(H x H) and X = all_codes x F. All eligible coding witnesses
  lie in X. A selector on the nonempty subsets of X is an ordinary Choice
  function bounded by Power((Power X) x X). No class Choice is required.
- Finite valuations can be represented by graphs in Power(omega x H).
  Syntax, contexts and finite syntactic derivations admit natural-number
  codes. Their uniformly collected relations can be bounded using products
  and finitely many powersets of these fixed sets.

Global data need not be elements of H. BZC can form Power H and further
fixed finite products/powersets after H has been supplied. There is no need
to collect another omega-sequence of hierarchy levels above H.

The checked supporting modules are HierarchyBounds, SuppliedHierarchy,
BoundedFamilies, BoundedProducts, BoundedBijections, BoundedIteration,
BoundedRecursion, BoundedChoiceSequence, BoundedDecoder,
BoundedDecodedSelection, and BoundedModelData. Their current semantic
equivalence proofs are in Ens, not derivations from the BZC axioms.

## Internal selection and remaining proof-translation obligation

MaterialLogic and MaterialBoundedSelection construct actual
MaterialSetTheory.derives MaterialZermelo.BZC proofs. Power Set and bounded
Separation collect the nonempty subsets, and material Choice supplies their
selector. Bounded Separation supplies each fiber; Extensionality proves
fiber uniqueness. The exact fiber predicate is internally equivalent to a
bounded predicate. Selection has internal totality, value correctness and
uniqueness proofs, and its selected-output subset has a literal bounded
Separation instance. No GCH or supplied hierarchy is used here.

MaterialPairs now derives existence, injectivity, uniqueness and
application/membership laws for the original non-Kuratowski pairs.
MaterialCartesian derives a uniform pair bound over arbitrary sets, exact
Cartesian-product existence and its application law. Its fixed finite
Power Set/Pairing/Union bound works without assuming transitivity or powerset
cumulativity of arbitrary inputs. The final product is a bounded-Separation
instance. These proofs need no Choice, GCH, supplied hierarchy, Replacement
or native semantic agreement theorem.

MaterialGraphs now derives arbitrary bounded graph collection, the exact
original application law and, for total uniquely valued relations, the existing
bounded no-junk/total/unique function laws and functional graph existence.
MaterialApplication directly derives the existing union-valued applyValueF
bridge at inhabited unique lookups. Its graph specialization derives the
value bound and uniqueness from the actual graph laws. These are material
deductions, without Choice, GCH, a hierarchy, native agreement or a completeness
principle.

MaterialValueBounds now derives the ORIGINAL three-union value bound from
the pair encoding and Union. MaterialSelectionValue bridges selector
application and union-valued applyValueF on inhabited fibers.
MaterialSelectedGraphs connects the LITERAL original selection_certificate,
derives its totality/uniqueness and collects its actual function graph.
Its bounded_formula_choice derives existence of a function satisfying any
total bounded source relation, constructing the selector and its value bound
internally. The existing bounded no-junk/total/unique function laws hold;
source uniqueness is not required. These deductions use BZC Choice but no
GCH, hierarchy or native semantic completeness principle.

Actual denotation-family instantiation and its INTERNAL totality/validity
premises remain to be derived before this can be used in the material model
soundness proof. The later native denotation-family construction is not
thereby an internal BZC proof.

MaterialClosure now derives monotonicity of the EXISTING positive Rule
syntax and least-set existence/minimality/closure/fixed-point laws inside
the ORIGINAL independent material calculus. MaterialClosureInduction obtains
bounded subset-invariant induction by Separation and minimality: proving the
exact property subset operator-closed is a remaining premise in applications,
not an assumed soundness theorem. MaterialModelClosure proves equivalence
with the LITERAL least_setF certificate and derives its closure, fixed-point
and induction laws. It constructs denotation/validity relation witnesses
inside Power H. These deductions use Power Set and bounded Separation, not
native agreement, semantic completeness, Choice, GCH or a hierarchy. The
remaining model-specific invariants, actual family totality and internal original
soundness remain open.

MaterialSemanticValidity now derives the literal original validity formula's
scope and input bounds in the material calculus, using MaterialNodes'
internal triple-code injectivity. MaterialValidityConstructors gives empty
and extension introduction with the original guards and explicit bounds.
Extension reuses the parent's least certificate; no closure table or native
agreement supplies the deduction. Establishing these guard premises in the
internal typing induction remains work; the constructor laws alone are not
material model soundness.

MaterialDenotationFamily instantiates internal bounded choice with the exact
existing family_formula. Internal ordered-pair uniqueness/equality
substitution identify its existential valuation with the original extension;
selected graph applications and bounded witness existence yield denotation
there. This discharges the choice-instantiation bridge, NOT totality of the
source family on original typed valid inputs. That explicit object-language
premise must be derived in the internal soundness induction, not imported
from original_family_formula_correct or ambient ModelSoundness.

MaterialValuationScoping now derives the original valuation-scope extension
inside the independent material calculus. It reuses the parent's actual least
certificate and extracts parent scope/bounds from original validity. Child
ambient bounds and pair-code membership in H remain premises. No native
tuple reconstruction, agreement or ambient soundness is used. At that
checkpoint, context-scope extension, typed-family totality and the
hierarchy/cardinal bridges remained open.

The subsequent MaterialContextScoping constructor derives context extension
and composes it with valuation extension and original validity_extension.
Neither child-scope certificate is assumed by validity_extension_scoped.
Declaration term scope, original declaration denotation/decoded membership,
and child/code bounds remain explicit. Extracting the declaration guard from
the original typing certificate is still open, as are typed-family totality
and the hierarchy/cardinal bridges. No native reconstruction is used.

This context-extension checkpoint passes fresh model compilation (857 closed
reports), the public theorem audit (seven closed reports), and actionlint/all
214 local CI stages including pristine upstream. Exact commands and evidence:
docs/direct-r-handoff/verification/bzc-material-context-2026-10-15/.
Recursive kernel checks of the new module, original model and core pass;
only the unchanged upstream context dependency remains, with no unsafe checks.

The subsequent MaterialTypingScopes bridge derives context/term/type scopes
from the actual original typing_formula, not from native typing agreement.
It proves typing-node injectivity internally and uses the final certificate's
fixed-point law to recover the guarded rule for the supplied fields.
validity_extension_typed now derives declaration scope and both child scopes
from original typing/validity. Semantic premises and child/code bounds remain
explicit. Internal typed-family totality, soundness/normalization and material
hierarchy/cardinal bridges remain open; this is not whole-model BZC soundness.

The valuation-scope checkpoint passes a fresh model build (851 closed reports),
the exact public-type audit (five closed reports), and all 213 local CI stages.
Its extension, original-model and original-core recursive kernel checks pass with only
the unchanged upstream context dependency. Exact commands and raw evidence
are in docs/direct-r-handoff/verification/bzc-material-valuation-scoping-2026-10-15.

The internal-family checkpoint passes fresh model compilation (847 closed
reports), the public-type audit (eight closed reports), recursive kernel
checks, actionlint and all 212 local stages including pristine upstream.
The only context dependency is unchanged upstream functional extensionality;
no unsafe checks. The independent original-core inventory is unchanged.
[Exact types, commands and logs](../../docs/direct-r-handoff/verification/bzc-material-family-instance-2026-10-15/COMMANDS.md)
retain compiler failures and diagnostic interruptions as well as successes.

This internal-validity checkpoint passes fresh model compilation (841
closed reports), explicit public types/assumptions (16 closed reports),
recursive kernel checks and all 211 local CI stages including pristine
upstream. The only kernel-context dependency is the unchanged upstream
functional_extensionality_dep; no unsafe checks. The independent original-
core inventory is byte-identical to the previous checkpoint.
[Exact commands, theorem premises and retained logs](../../docs/direct-r-handoff/verification/bzc-material-validity-2026-10-15/COMMANDS.md)
include failed attempts, diagnostic interruptions/timeouts and final successes.

The preceding selection checkpoint's fresh model compilation passes with 744 closed reports; an explicit public
type audit prints 20 closed transitive reports. Recursive kernel checks pass,
with only the unchanged upstream context dependency and no unsafe checks.
Actionlint and all 198 local CI stages pass, including pristine upstream.
[Exact commands, hashes, types and logs](../../docs/direct-r-handoff/verification/bzc-material-selection-2026-10-15/COMMANDS.md)
record all compiler failures and successes. No timeout or interruption. This
is a verified internal bounded-selection step, not the completed material
model-soundness reduction.

The subsequent original-pair/Cartesian checkpoint passes a fresh model build
with 772 closed reports, an explicit public-type audit with 30 closed reports,
and recursive checks with only the same upstream context dependency and no
unsafe checks. Actionlint and all 200 local stages pass. The exact material
pair and product statements, hashes, compiler failures and successful checks
are retained in the
[new checkpoint](../../docs/direct-r-handoff/verification/bzc-material-cartesian-2026-10-15/COMMANDS.md).
A pre-optimization diagnostic profile timed out at 60s; the complete build
passed, and the final source uses positional witness receipts. This is not
a completed whole-model BZC reduction.

The subsequent generic graph/application checkpoint passes fresh model
compilation with 788 closed reports, two public-type audits with 18 closed
reports each, and recursive checks with the same upstream context dependency
and no unsafe checks. Actionlint and all 202 local stages pass. No timeout
or interruption. These verify arbitrary bounded graph/function laws and the
inhabited unique lookup/applyValueF bridge, not their composition for selected
denotation families. In particular, the original selection_certificate uses
value_bound c (three unions of c); at that checkpoint its actual material
derivation and composition were still open (now supplied by the modules above).
[Exact commands, types, hashes and logs](../../docs/direct-r-handoff/verification/bzc-material-graphs-2026-10-15/COMMANDS.md)
retain all compiler failures and successful checks.

The original-selected-graph checkpoint passes fresh model compilation with
805 closed reports, an explicit public-type audit with 19 closed transitive
reports, and recursive checks with the same upstream context dependency and
no unsafe checks. Actionlint and all 205 local stages pass. These check the
three-union bound and the LITERAL selected predicate's graph/function laws
and bounded-formula choice, not internal denotation-family totality or whole
model soundness. [Exact commands, types, hashes and logs](../../docs/direct-r-handoff/verification/bzc-material-selected-graphs-2026-10-15/COMMANDS.md)
retain all failures and successes; no timeout or interruption.

The internal-positive-closure checkpoint passes fresh model compilation
with 827 closed reports, an explicit public-type audit with 24 closed
transitive reports, and recursive checks with only the unchanged upstream
context dependency and no unsafe checks. Actionlint and all 208 local stages
pass, including pristine upstream. These verify internal positive closure,
bounded subset-invariant induction and the literal denotation/validity
certificate witnesses/fixed points, not model-specific invariants or internal
original soundness. [Exact commands, types, hashes and logs](../../docs/direct-r-handoff/verification/bzc-material-model-closure-2026-10-15/COMMANDS.md)
retain all failures and successes; no timeout or interruption.

The native choice paths illustrate the proof-translation issue:

    relation_candidates B P x := Comp B (P x).

DenotationChoice.denotation_family_choice and PairedChoice still instantiate P
with native denotation predicates. BoundedDenotation now supplies a bounded
formula with same-value agreement on original typed valid inputs, and
BoundedDenotationChoice reconstructs selected denotation graphs with that
formula, including product/lambda realization. The earlier native soundness
proof still uses its original choice paths: the later agreement proof uses
ambient soundness and cannot be imported back as an internal justification.
Likewise the original native graph/family_range definitions accept Ens-valued Rocq functions.
A bound for their outputs does not certify these constructions in material BZC.

The concrete bounded construction now certified natively avoids assuming
arbitrary-predicate separation for the model definitions. It encodes the relevant
judgments (syntax, context, valuation and value) in a fixed set J, using
the bounds above. Encode type families and body functions by set graphs
in Power(H x H), and express the original denotation rules as positive
closure conditions on R subset J. With these bounds, all quantifiers in
the closure predicate range over fixed sets, including Power J. Then the
least closed relation can be defined by bounded Separation:

    D = {j in J | forall R in Power J, Closed(R) -> j in R}.

For a positive bounded rule operator, the intersection is itself closed:
premises in D hold in every closed R, so each conclusion belongs to every
such R. This also gives the usual induction principle for bounded
properties. It avoids collecting an unbounded sequence of approximation
stages or a set of all denotation derivation trees.

### Checked generic positive-closure construction

[BoundedClosure.v](BoundedClosure.v) now proves this construction, not just
its set bound. Its `Rule` syntax allows bounded formula guards, recursive
membership premises, conjunction, disjunction, implication with a
relation-free guard, and bounded universal/existential premises. The
evolving relation cannot occur in guards or quantifier bounds. Positivity
and monotonicity are therefore enforced/proved, not hypotheses asserting
the desired closure. `rule_formula_correct` certifies compilation into the
existing pure-membership bounded language. There are no arbitrary Prop atoms.

The module distinguishes three levels of verification:

- `least_spec`, `least_closed`, `least_minimal`, and `least_fixed_point`
  prove the meaning, closure, minimality, and fixed point of the bounded
  separation definition in Ens.
- `candidate_exists_in_BZC` is an actual derivation in the material deduction
  system of the candidate-existence separation instance. Its supplied Q
  parameter is instantiated with Power J for least closure. This is not
  yet a material deduction of all closure properties or of PTS soundness.
- `least_closure_from_bounded_separation_and_power` proves existence,
  minimality, closure, and the fixed-point membership equivalence for an
  arbitrary domain and membership relation, from ONLY the Power Set axiom
  and Separation for syntactically bounded formulas. Its statement does
  not mention Ens. `bounded_closure_induction` gives induction for bounded
  predicates in the same setting. Neither result needs Replacement,
  Choice, GCH, hierarchy existence, or unrestricted comprehension. These
  are model-independent semantic consequences of the stated schemas,
  not an implementation of a proof-theoretic completeness argument.

The auxiliary sets in this proof are Q = Power J, the closure D subset J,
the one-step image F subset J, and an induction subset C of D. Thus this
recursive-closure step requires no further collected hierarchy above the
fixed judgment bound and no transfinite sequence of stages.

This settles the generic least-closure step's foundation strength. Its native
denotation/validity instances are now checked, but internal material
soundness is not. The following
constituents are now proved:

- GraphDenotation.original_graph_agreement replaces original family
  witnesses by graphs in Power(H x H), preserving the SAME value for every
  original typed term and valid valuation. Forgetting graphs recovers
  original denotation unconditionally. Local code-family extensionality is
  derived from proved original coherence, not added as an assumption.
- DenotationCoding proves injective codes for original annotated syntax,
  contexts, valuations up to equality, and scope-tagged judgments. All
  original typed valid judgments belong to H itself. Tuple coding and
  membership in a supplied candidate relation have bounded certificates.
- BoundedDenotationFamily.original_family_formula_correct certifies the
  actual universal recursive premise under a binder. Graph application,
  valuation extension and child judgment coding use bounded guards; the
  candidate relation occurs only in a positive membership atom. No
  denotation-agreement premise is assumed in this certificate.
- BoundedSemanticProduct.semantic_function_set_formula_correct gives an
  actual bounded formula for the dependent-function set used by original
  semantic_product, with code-valued graph families and the bounded decoder.
  Its agreement needs the supplied hierarchy and family-code bounds, not
  Choice, cardinal comparison/GCH, or original typing soundness.
- BoundedSemanticOperations certifies the SAME original selected product
  code/bijection, lambda encoding and total application. Its formulas
  quantify and certify the selected witnesses internally. Restricting body
  graphs excludes junk edges; application agreement needs no membership
  premise for its function/argument values. The operation theorems retain
  the existing explicit model and rank/family-bound premises. These are
  proved bounded predicates, not a material construction of those premises.
- BoundedSyntax certifies original annotated constructor recognition,
  context/valuation extension, scope successor and uniform valuation lookup
  for every Fin index. A formula-defined tail graph and bounded recursion
  supply lookup; no native lookup table or collected range of tuple tails
  is assumed. The proof needs only the hierarchy and valuation bounds.
- BoundedDenotationLeaves assembles the actual sort/variable branches,
  excludes all other constructors and proves agreement with original
  denotes, including its equality closure. There is no Choice, GCH or
  original soundness premise. The sort branch uses the existing uniformly
  bounded tripling graph for the original code repr(sort k).
- BoundedWeakening defines index and annotated-term weakening by positive
  bounded least closures. For every original term, scope and binder cutoff,
  membership agrees exactly with the code of original Syntax.rename, and
  hence with shift and Context.wr. Outputs are arbitrary sets, not assumed
  to be preselected valid syntax. Its formula certifies both auxiliary
  relations inside Power H. The two candidate-existence separation instances
  have actual BZC derivations; the agreement proof is still an Ens theorem.
  Soundness needs no hierarchy premise; completeness uses the supplied
  hierarchy only to bound nodes. Neither direction assumes Choice, GCH or
  original typing soundness.
- BoundedContextLookup certifies original Context.index for every context and
  Fin index, including the shift at every extension. Its formula certifies
  both weakening relations and the lookup relation inside Power H.
- BoundedSubstitution certifies original Syntax.push, subst_at and subst for
  every term/cutoff/replacement and arbitrary output set. Annotations and
  binder lifting are preserved. Its formula certifies all four auxiliary
  least relations internally, not through an operation-table hypothesis.
- BoundedReduction certifies original one-step annotated beta reduction.
  Soundness reconstructs a native successor at the SAME scope from a native
  source and arbitrary accepted output. Its beta guard uses the full checked
  substitution certificate, not a supplied substitution graph.
- BoundedConversion certifies counted finite forward paths, reconstructing
  each native intermediate by induction on the count. The bounded conversion
  formula uses two such paths to one common value. Original confluence then
  proves exact agreement with DefEq.def_equiv for every original term pair.
  It does not assume all members of an arbitrary transitive closure are
  scoped. All counters range over omega_codes; no external length/rank bound
  or normalization theorem is assumed. These four modules' agreement theorems
  need no Choice, GCH or original soundness premise. Completeness uses supplied
  hierarchy bounds; their candidate-existence separation instances have
  material BZC derivations.
- BoundedScoping certifies scoped original terms, contexts and H-valued
  valuation tuples by positive bounded least closures. Soundness reconstructs
  actual Term nat n, Ctx nat n and Fin n -> Ens witnesses from arbitrary
  accepted set codes. Term judgments use finite depth counters; context and
  tuple judgments use their lengths. All annotations and all scopes are
  retained. The final formulas quantify and certify the auxiliary least
  relations inside Power H; neither a native syntax table nor a normalization
  bound is assumed. Soundness needs no hierarchy premise, and completeness
  uses only the supplied envelope. There is no Choice, GCH or original
  soundness premise. Three candidate-existence instances have actual material
  BZC deductions. These are still native agreement proofs, not internal
  derivations of all syntax/semantics metatheory in material BZC.
- BoundedTypingRules and BoundedTyping certify all six ORIGINAL RankSorts
  Typing.typ rules, including the product-rank arithmetic, full original
  context lookup, annotated substitution and beta conversion certificates.
  Finite height induction reconstructs native derivations from arbitrary
  accepted codes. Completeness proves every original derivation has a
  certificate at every sufficiently large height. BoundedWellFormed certifies
  inhabitation of original Preservation.wf using context length and the full
  typing formula. Both formulas certify their own least relations inside
  Power H; both candidate-existence instances have material BZC deductions.
  No replacement checker, semantic soundness, Choice or GCH is a premise of
  the agreement theorems. Supplied hierarchy bounds remain explicit.
- BoundedDenotationRanks certifies a uniform rank for a domain code and all
  values of a set-graph family over its decoded domain. Its quantifiers range
  over omega_codes, Power omega_codes and the indicated domain/universes;
  it uses the actual bounded universe/decoder graphs. The native reference
  family predicate and rank bound are not supplied as formula parameters.

- BoundedDenotationGuards composes uniform ranks and actual selected semantic
  operations into bounded guards. Ranks and selected witnesses are quantified
  internally, not supplied as numeric bounds or native predicates. Fourteen
  fixed parameters give the actual bounded model data, not denotation tables.
- BoundedDenotationRules gives the complete positive bounded operator on
  scope/context/valuation/annotated-term/value tuples. All five branches use
  scoped-code certificates; lambda/application embed full original typing
  certificates. Individual and universal-family recursive premises are
  positive. Branch/one-step equivalence holds for arbitrary candidate sets.
  The relation is the generic least closure; the final bounded formula
  quantifies and certifies it inside Power H. Closure, minimality and formula
  equivalence to membership in that relation are unconditional. Its candidate
  bounded-Separation instance has an actual material BZC deduction. The two
  following modules prove native agreement with original Denotation.denotes.
- BoundedDenotationSoundness proves native soundness of that least relation
  on original syntax and H-valued valuations, without requiring input typing
  or ambient soundness as a premise. Original internal typing witnesses are
  reconstructed from their bounded certificates. The comparison subset used
  in the leastness proof is unrestricted native Comp, ONLY as an Ens proof
  device; it is not the model's bounded definition or a material BZC step.
- BoundedDenotation proves completeness by graph-denotation induction on
  original typed valid inputs. Original typing inversions and proved ambient
  rank/membership soundness supply the ranks and bounds. The final iff equates
  the actual bounded judgment formula with original Denotation.denotes at
  the SAME value for all such inputs. bounded_original_typing_sound packages
  native original soundness with these bounded witnesses, retaining native
  validity and the supplied model parameters. It is not a material deduction.
- BoundedDenotationInterface supplies composable raw-field denotation and
  decoded-membership formulas. BoundedSemanticValidity certifies original
  valid_valuation by positive least closure; its final formula certifies
  the auxiliary relations internally. Soundness reconstructs arbitrary
  accepted context/valuation codes without requiring well-formedness;
  completeness on original well-formed contexts uses proved native ranks.
  Its candidate-existence instance is a material BZC deduction.
- BoundedDenotationChoice instantiates formula-defined selection with the
  actual denotation predicate under a binder, constructing the extended
  valuation inside the formula. Both candidate fibers and the selected graph
  use bounded formulas. Product/lambda realization use these graphs. Lambda
  compatibility follows from established native membership soundness, not
  a new hypothesis. The earlier native soundness proof remains unchanged;
  this later agreement layer is not an internal replacement for it.

The work still required is internal translation of the soundness and
normalization arguments and the material cardinal/GCH/hierarchy bridges.
The native graph-agreement proof
uses the established ambient soundness theorem for value bounds and
coherence; it cannot serve as an assumed internal BZC soundness theorem.
The denotation and validity least-closure equivalences are proved natively, but their native
comparison separation and induction are not internal material derivations.
The actual denotation-family application of bounded choice is now checked
natively; its reliance on native agreement and membership soundness remains
explicit and does not discharge the internal translation.

Therefore the audit supports the hierarchy-augmented theory as the target
for this same construction, but does not upgrade the present Rocq results
to a completed BZC theorem. Neither the ordinal-collapse issue nor this
remaining internal soundness argument may be hidden in a new axiom.

## Verification for this audit

The validity/choice checkpoint adds BoundedDenotationInterface,
BoundedSemanticValidity and BoundedDenotationChoice. Fresh model compilation
passes with 725 closed reports; the explicit public-type audit prints 18
closed transitive reports, exposing original RankSorts and exact supplied
parameters. Recursive kernel checks pass with the unchanged upstream context
dependency and no unsafe checks. Actionlint and all 196 local stages pass,
including pristine upstream and the three new stages.
[Exact commands, hashes, theorem types and raw logs](../../docs/direct-r-handoff/verification/bzc-validity-choice-2026-10-15/COMMANDS.md)
retain all compiler errors and successful checks. No compiler process was
interrupted; the user resumed after the successful validity build. This
verifies native original validity and formula-defined denotation selection,
including product/lambda realization, not internal material BZC soundness.

The denotation-agreement checkpoint adds BoundedDenotationSoundness and
BoundedDenotation. Fresh model compilation passes with 708 closed reports;
the explicit public-type audit prints 15 closed transitive reports and
exposes original RankSorts in the main equivalence/soundness types. Recursive
kernel checks pass with the identical upstream context dependency. Actionlint
and all 193 local CI stages pass, including pristine upstream and both new
stages. [Exact commands, hashes, theorem types and raw logs](../../docs/direct-r-handoff/verification/bzc-denotation-agreement-2026-10-15/COMMANDS.md)
retain all compiler failures and successful checks. No timeout, interruption,
new axiom or disabled check. This verifies native same-value least-relation
agreement, not an internal material BZC soundness deduction.

The complete-operator checkpoint adds BoundedDenotationGuards and
BoundedDenotationRules. The fresh model audit passes with 694 closed reports;
the explicit public-type audit prints 16 closed transitive reports (15 new
endpoints plus original soundness). Recursive kernel checks pass with the
identical upstream context dependency. Actionlint and all 191 local CI stages
pass, including pristine upstream and both new stages. [Exact commands, hashes, theorem types and raw logs](../../docs/direct-r-handoff/verification/bzc-denotation-rules-2026-10-15/COMMANDS.md)
retain compiler errors and the explicitly interrupted slow application/profile.
No timeout or disabled check occurred. This verifies the complete positive
operator and its one-step meaning, not least-closure agreement with original
denotation or internal material soundness.

The original-typing checkpoint adds BoundedTypingRules, BoundedTyping,
BoundedWellFormed and BoundedDenotationRanks. The fresh model audit passes
with 679 closed reports; the explicit public-type audit prints 31 closed
transitive reports. Recursive kernel checks pass with the identical upstream
context dependency. Actionlint and all 189 local CI stages pass, including
pristine upstream and all four new stages. [Exact commands, source hashes, theorem types and raw logs](../../docs/direct-r-handoff/verification/bzc-original-typing-2026-10-14/COMMANDS.md)
retain the compiler errors and the explicitly interrupted slow rewrite/profile.
There was no timeout, new axiom, modified calculus or disabled check. This
verifies the original typing/wf formulas and uniform rank guard, not the full
denotation operator, semantic validity or internal material soundness proof.

The scoped-syntax checkpoint adds BoundedScoping. A fresh model audit passes
with 649 closed reports; the explicit public-type audit prints 23 closed
transitive reports. Recursive kernel checks pass with the identical upstream
context dependency. Actionlint and all 185 local CI stages pass, including
pristine upstream and the new scoping stage. [Exact commands, source hash, theorem types and raw logs](../../docs/direct-r-handoff/verification/bzc-scoped-syntax-2026-10-14/COMMANDS.md)
retain both compiler errors and all successful checks. No timeout or
interruption occurred. This verifies original term/context/tuple reconstruction
and completeness, not original typing or the complete material BZC reduction.

The original-operations checkpoint adds BoundedContextLookup,
BoundedSubstitution, BoundedReduction and BoundedConversion. Fresh model
compilation passes with 627 closed reports; the explicit public-type audit
has 38 closed transitive reports. Recursive checks pass with the unchanged
upstream context dependency. Actionlint and all 184 local CI stages pass,
including pristine upstream and all four new stages. [Exact commands, hashes, theorem types and raw logs](../../docs/direct-r-handoff/verification/bzc-original-operations-2026-10-14/COMMANDS.md)
retain all compiler errors and the explicitly interrupted timing/build pair.
There were no timeouts in this checkpoint. This verifies the stated original
operation/conversion certificates, not the complete material BZC reduction.

The weakening checkpoint adds BoundedWeakening and its CI stage. A fresh
model audit passes with 590 closed reports; the explicit public-type audit
has 21 closed transitive reports. Recursive kernel checks pass with the
unchanged upstream context dependency; actionlint and all 180 local CI
stages pass, including pristine upstream. [Exact commands and logs](../../docs/direct-r-handoff/verification/bzc-weakening-2026-10-14/COMMANDS.md)
retain all failures, one diagnostic timeout and two explicitly interrupted
diagnostic/build runs. These results check original weakening, not the
still-open original typing guards or complete material reduction.

The syntax/leaf checkpoint adds the two modules described above. Fresh model
compilation passes with 570 closed reports; the explicit public-type audit
has 18 closed transitive reports. Recursive checks pass with the unchanged
upstream context-level functional-extensionality dependency. Actionlint and
all 179 local CI stages pass. [Exact commands and raw logs](../../docs/direct-r-handoff/verification/bzc-syntax-leaves-2026-10-14/COMMANDS.md)
include all compiler errors and the successful timing profile. No timeout
occurred. The complete denotation operator and BZC reduction remain open.

The semantic-operation checkpoint adds the fifth module and one CI stage.
Fresh model compilation passes with 553 closed reports; the explicit audit
prints the full public types and 12 closed transitive assumption reports.
Recursive kernel checks pass with the unchanged upstream context-level
functional-extensionality dependency. Actionlint and all 177 local CI stages
pass. [Exact commands and raw logs](../../docs/direct-r-handoff/verification/bzc-semantic-operations-2026-10-14/COMMANDS.md)
also retain compiler errors, explicitly terminated elaboration profiles and
two transient Dune-lock failures. No command timeout or hosted CI success is
claimed. This verifies the operation certificates, not the full BZC reduction.

The subsequent denotation continuation adds the four modules described
above. Fresh model compilation passes with 544 closed source-level reports;
the explicit public-type/assumption audit passes with 16 closed reports.
Recursive kernel checks and all 176 local CI stages pass, including pristine
upstream. The unchanged upstream context-level functional-extensionality
dependency is recorded separately from the closed theorem reports.
[Exact commands and raw logs](../../docs/direct-r-handoff/verification/bzc-denotation-coding-2026-10-14/COMMANDS.md)
include all failed incremental attempts as well as the successful builds.
These verify the stated constituent lemmas, not a completed material BZC
model theorem. The source and parameter boundary above remains in force.

The positive-closure continuation is based on bbed0780 (after the physical
move under theories/). A targeted baseline and all 172 local CI stages pass,
including pristine upstream and the new closure stage. Incremental closure
compilation prints ten closed reports. Fresh recompilation, explicit public
types, recursive kernel evidence, exact commands and retained failures are
recorded in
[the continuation logs](../../docs/direct-r-handoff/verification/bzc-bounded-closure-2026-10-14/COMMANDS.md).
This does not change the whole-model foundation boundary above.

Earlier audit, before that continuation:

HEAD c91f9564856a2a94afb7e2d55432693ae2d92bf0. Proof sources unchanged.
The targeted baseline build exited 0 (cached). A newly executed compiler
audit printed the full theorem types and 14 closed Print Assumptions
reports, exit 0. This verifies the existing supplied-parameter theorems;
it does not prove the foundation reduction. Commands and raw logs are in
docs/direct-r-handoff/verification/bzc-foundation-audit-2026-10-14/.
