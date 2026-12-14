# Typed preservation for the arithmetic pass

The logical library is `ManuscriptPassPreservation`. All public deductions
below use the object language of `ElementaryArithmetic`. The two pass inputs
have the wire formats of `PassMachine.full` and `PassMachine.labels`. The
typing rows belong to `ManuscriptArithmeticTyping.TypingProgram` and the raw
operations belong to the original checker.

| Declaration | Checked interface |
| --- | --- |
| `Frozen.preserve`, `Frozen.uniform` | A pass on a sort, variable or product reuses the original six-rule certificate at its original classifier and grade. The label output equals the input and the count is zero. Trailing conversions on that certificate are allowed. |
| `Firing.fired` | An actual `Children` row for a pair of processed lambdas with flag one supplies both original substitution rows, at cutoff zero, in the specified raw service table. |
| `VariableBeta.from_link`, `VariableBeta.uniform` | From such a row with both bodies the same physical variable, a principal `CVar` body certificate, an arbitrary operand certificate at the binder's domain and grade, and the actual classifier substitution, derive bounded witnesses for the output certificate and index. The output has the substituted classifier and the body's grade, at the old depth and in both old telescopes. |
| `FamilyStep.step`, `FamilyStep.uniform` | For an arbitrary written contextual operand step from `u` to `v`, construct a checked `Tree` equation between the raw results of substituting them in an arbitrary dependent family. The code is `FamilyStep.code A B u v e`. |

`VariableBeta.frame` names the arguments in the order used by its closed
23-variable sentence. The final four parameters are the pass width, pass
table, degree and lambda tag. `environment` gives the two models, room,
operand typing and classifier substitution. `body` uses
`CVar [index]` under the extended type and grade telescopes. `firing` uses
the same index for the full and label bodies.

At index zero the result gives the original operand proof, subject and labels.
At a positive index it gives a written predecessor, its new `CVar` proof,
and identical subject and label variables. The original lookup and natural,
shift and substitution rows determine the witnesses. For capacity
`VariableCertificate.room V W n D E g b` requires the service width, depth,
two telescopes and result grade to fit in `b`, and `Workspace.price b ≤ V`.
There is no per-subject tower schedule in this deduction.

`FamilyStep` takes the original scope rows for the family abstraction and
both operands, a `Substitute` row for each endpoint, and the actual
`Context` row in the joint six-rule table. It writes both beta steps, the
operand congruence, the reversed first beta and the two transitivity nodes.
Four applications of `Workspace.price` to the sum of the service width and
the written step code suffice to store the rows. Its scope includes steps at
arbitrary depth in the operand. The resulting equation acts on raw terms.

## Binder grades

`ManuscriptPassSubstitution.GradeSplice.initial_uniform` proves the
grade-lookup map for deleting the newest declaration. `lift_uniform`
extends it across a binder carrying the same numerical grade on both sides.
The left and right telescopes can otherwise differ. Below the cutoff the
destination retains the same index, at the cutoff the source lookup recovers
the deleted grade, and above it the destination drops one index. These are
actual `Maximum` rows of the six-rule table. For query bound `b` the lift
requires the previous destination telescope and the new grade to fit in
`b`, and `Workspace.price b ≤ V`. Classifier lookup through the
corresponding type telescopes is a separate obligation.

`VariableErasure.generate` constructs the erased substitution for a
variable body from the original scoped terms. `RedexErasure.uniform` uses
a fired pass link, the input application's erasure and its scope in the
smaller service model. It returns bounded witnesses for the operand and
output erasures, their two actual `Code` rows, and an original contextual
beta step between the supplied input erasure and the new output erasure.
Its 19-variable sentence includes service widths `B ≤ W`,
`ArithmeticRawSubstitutionModelSyntax.target B ≤ W` and `Workspace.price W ≤ V`.

## Labels on six-rule certificates

The library `ManuscriptPassLabels` uses a separate six-clause table.
`CertificateLabels.paired LV LH TV TH n D E c s h T g` conjoins the
six-rule typing row for subject `s` with the label row for `h`, using
the same certificate `c` in both rows. `LabelViews.lambda` exposes its
two stored grades and the child label row. `LabelViews.conversion`
forwards the child's labels through the conversion.

For each native six-rule derivation `J`, `Quotation.realize` constructs an
EA deduction of the row for `SixCode.certificate J` and
`PassMachine.labels (ActiveLabels.select J)`, given the label model and
width covering `Quotation.cost J`. The proof recurses on the native
derivation, including its conversions.

`ZeroPass.no_change` proves in EA that any pass row with count zero returns
exactly its input subject and labels. Bounded induction on the numeric
subject handles arbitrary nesting. `ZeroPass.paired` transports the same
certificate, classifier and grade. `PairedVariable.uniform` constructs a
paired output for a fired principal variable body from a paired operand
and the typing, room and substitution premises of the variable case.

## Classifier lookup across one binder

`ManuscriptPassLookup.BinderLookup.newest` and `older` recover a lookup
in the extended destination telescope at the **actual output classifier**
of a substitution at the lifted cutoff. The old declaration or lookup
value `t` becomes `s` under substitution at `k`. Crossing a binder
shifts the operand from `u` to `v` and the old classifier from `t` to
`h`. If the actual substitution at `Succ k` returns `y` on `h`,
`shifted_classifier` proves the original row `Shift[0;s;y]`.
The proof constructs a shift of `s`, writes the lifted substitution
using `ArithmeticSubstitutionLower.substitute_transport`, and identifies
the results by functionality.

For the newest declaration, a source lookup at zero supplies the shift
out of the old declaration. For an older declaration, the two source
lookups identify the old shift using lookup functionality. The preceding
destination lookup supplies the shifted index branch. Both cases pay
for the new address using `Workspace.price Z ≤ W` where `Z` is the shift
service width and `W` the destination width. The ordinary original
checker guards are `Code[D]` for the destination context at zero and
`Code[A′]` for the appended declaration at a successor.

The closed object-EA sentence `BinderResult.uniform head` quantifies all
21 registers and constructs the classifier. Given the source and scope
rows, the declaration substitution `Substitute[k;u;t;s]`, the operand
shift `Shift[0;u;v]` and the lookup guards above, it produces one
`y ≤ Z` and three actual rows.

- `Shift[0;s;y]` in the shift service.
- `Substitute[Succ k;v;h;y]` in the destination service.
- `Lookup[extend D s;0;y]` for the newest declaration, or
  `Lookup[extend D A′;Succ j;y]` for the older declaration.

The older case takes the lookup in the shorter destination context at
`j` and both corresponding lookups in the source. The models at
widths `B,V,Z,W` respectively handle the old substitution, the operand
scope, the shifted fields, and the final lookup. The proof constructs
the scope of the substituted declaration using
`ArithmeticSubstitutionScope.scope_substitute`. The explicit guards are `scope_limit B ≤ V`, `ArithmeticShiftEnvelopes.limit V ≤ Z`,
`ArithmeticSubstitutionTransportCarrier.limit Z ≤ W`, and `Workspace.price Z ≤ W`. Their exact
definitions are in [BinderResult.setup](lookup/BinderResult.v).

For an input width `B ≤ v`, take `V = it54(v)`, `Z = it33(V)`,
and `W = it256(Z) = it343(v)`, where `it` iterates exponentiation.
The scope, shift and substitution expressions have heights 54, 33 and 74.
The last 256 levels cover both the substitution expression and the written
lookup address. This pays for one extension of a surviving classifier.
[Closed arithmetic deduction](verification/lookup/LookupHeight.v)

## At the deleted index

`ManuscriptPassDeleted.SelectedLookup.invariant B R W T k D A` says that
every physical `Lookup[D;k;h]` in the source model gives
`Shift[k;A;h]` in the receiver. Here `A` is the operand's classifier
in the shortened context. `initial` obtains this invariant from a newest
declaration at zero. `extend` takes the same two models, one original
`Shift[0;A;A′]` in the source model, and `Workspace.price B ≤ W`.
It derives the invariant at `Succ k, extend D C, A′` for any younger
declaration `C`. The earlier and later invariants use the same widths.
The proof inverts the outer lookup to recover its predecessor and
completes the ordered square of shifts at its actual address.
`uniform` quantifies all nine registers in EA.
[Invariant and deductions](deleted/SelectedLookup.v)

`DeletedIndex.selected` consumes this classifier shift, `Natural[idx;k]`,
and the actual subject, label and classifier substitutions. Given the
operand's paired typing in the shortened context, it obtains paired typing
at all three substituted outputs with the very same certificate and grade.
[Selected-variable deduction](deleted/DeletedIndex.v)

## Substitution through a deleted telescope

`Survivors.initial` and `SurvivorLift.uniform` transport each surviving
variable's classifier lookup. Given an insertion of numerical index `j`
to `i`, an original `Lookup[C;i;h]` and the actual
`Substitute[k;u;h;y]`, the map returns `Lookup[D;j;y]`. All six raw
models are the same before and after a binder extension. The successor
case constructs the predecessor substitution from its scope and completes
the new lookup at its physical address.
[Quantified extension](telescope/SurvivorLift.v) and [predecessor construction](telescope/SurvivorStep.v).

`ManuscriptPassVariableDeletion.Contexts.initial` and `Contexts.extend`
maintain this map, the selected-index classifier shift, the grade lookup
map and a six-rule well-formed destination context. The extension takes the
substituted declaration's erasure and its decoded grade. The shift of the
operand classifier lives in the fifth raw model, alongside the operand
shift. The source lookups stay in the first model.
[Context extension](variables/Contexts.v) and [classifier shift](variables/SelectedBank.v).

`Principal.from_certificate` starts with a physical earlier `CVar` at
an arbitrary depth and cutoff. Under the hypotheses in `Branches.site`,
it returns one bounded certificate for the actual substituted full term,
marks and classifier with its original grade. The two surviving branches
write a variable certificate. The above-cutoff branch obtains the encoded
predecessor from the physical substitution. The deleted index reuses the
supplied weakened operand certificate.
[Principal deduction](variables/Principal.v) and [three branches](variables/Branches.v).

The deletion maps may use scratch models wider than the round bank.
`Recovered.uniform` proves in EA that a lookup at index `i < n`
can be recovered in the paid raw table from any donor lookup and a
destination context at width `B`. The raw receiver needs `it76(B)`.
`RoundLookup.put` returns the literal `Actions.output` for the surviving
variable, using the physical widths 1280, 1536 and 1792. It requires
the context witness width to fit under `it1204(v)` and the grade
telescope and result grade to fit under `Room.raw v`. The mapped
classifier and its donor may come from wider internal tables.
[Lookup recovery](variables/Recovered.v) and [round output](variables/RoundLookup.v).

`DeletedApplication.application` writes the paired application after a
deletion at any cutoff. The source diagram contains the old instantiation,
the substituted result, the raised replacement and the two substituted
children. The proof builds its own checker for the interchanged substitution,
then reconstructs it in the receiver. The exported raw width is `it153(v)`
when the depth, substituted body and substituted argument fit in `v`.
The combined application construction also needs the ordinary typing
address charge on the child fields. [Construction](outputs/DeletedApplication.v).

## Signed erasure and certificate joins

`PassErasure.fire` joins the two recursive signed paths and the final
original beta substitution. `PassErasure.families` allows both the body
and the operand to change. It uses a signed body path under the binder,
a signed operand path at the parent depth and one original substitution
at each endpoint. `ErasedOutput.fired` and `ErasedOutput.classifier`
take the paired result of `ManuscriptErasureSubstitute.Answer.result`
and the actual endpoint erasures. Their proofs identify the substituted
endpoints by erasure functionality. The last signed receiver covers
`it640(W + P)`, with separate room for abstraction and application.
[Path construction](joins/PassErasure.v) and [endpoint identification](outputs/ErasedOutput.v).

`Retained.from_path` consumes an existential signed classifier equation
and the processed child certificates. At a retained application it writes
`CApplication` and then `CConversion` in both the six-rule and the label
table. A single charge `Workspace.price b` covers all four addresses
when `b` bounds the sixteen written fields and the signed proof cap.
[Paid certificate deduction](outputs/Retained.v).

`CutBeta.root` carries an annotated contextual beta contraction through
deletion at arbitrary cutoff. It takes the original contraction, the
substitutions of its two endpoints and the ordinary scopes. It recovers
the substituted annotation, body, argument and binder shift from the
substitution on the redex. Its bounded witness is a physical `SContract`
on the two literal endpoints in the target `Context` table. For source
raw width `C`, it uses `it153(C)` of raw room and `it256(C)` of typing
room. [Arbitrary-cutoff beta leaf](outputs/CutBeta.v).

## Recovering physical outputs from scratch deductions

`DonorLookup.at_round` takes the context and its surviving lookup from two
independent raw models. It constructs the shortened context internally
and returns the paired variable certificate in `Actions.output` on the
actual receiving bank. Depth and the type telescope may reach
`it1092(v)`. The context and lookup reconstructions together use at most
188 additional levels and land in `Room.raw v = it1280(v)`.
[Receiver deduction](compact/DonorLookup.v).

`ErasedCut.from_fields` runs the full `ManuscriptFixedSubstitute.Endpoint.construct`
on the supplied `Code` and `Substitute` rows at any cutoff. It identifies
the result with a recomputation in the supplied raw receiver. The required
raw capacity is `ArithmeticSubstitutionModelRecovery.size m`, bounded
by `it153(m)` in `DeletedApplication.cost`, for `m` bounding only the
depth, erased operand and erased body. The output `Code` can be in
a separate six-rule model. `PassCuts.fired` and `PassCuts.classifier`
join the resulting physical rows with the recursive signed paths.
[Endpoint recovery](compact_erasure/ErasedCut.v) and
[pass deductions](compact_erasure/PassCuts.v).

`ContextParent.route` opens both physical substitutions for each of the
six contextual parents. It identifies both copies of the unchanged
sibling and the two shifted replacements under a binder. It stores the
lifted step with its certificate bounded by the elementary envelope at
the original parent key. `EndpointScopes.endpoints` proves both raw
scopes for every symbolic contextual or signed row by bounded induction.
`Midpoint.construct` uses a transitivity child to produce its substituted
midpoint and scope. The signed constructor joins use the same receiver
and envelope. [Contextual parents](signed_cut/ContextParent.v),
[endpoint scopes](signed_cut/EndpointScopes.v), [midpoint](signed_cut/Midpoint.v)
and [signed constructors](signed_cut/SignedJoins.v).

## Signed substitution at a physical round

`Allocation.open_tables` allocates the five tables of the original raw
substitution machine under bounded existential elimination. At arbitrary
cutoff, `OffsetOperand.enter` identifies the actual shifted replacement
with the next offset of the same original operand. `SignedCases.trans`
constructs one substituted midpoint and uses it in both shorter signed
children. [Allocation](signed_walk/Allocation.v) and [midpoint join](signed_walk/SignedCases.v).

`RoundFunds.fund` takes source raw and six widths at most the incoming
digit `v`. Its scope basis is `it153(v)`, its raw substitution target
fits `it409(v)`, and the signed envelope uses base `it768(v)`.
It pays all signed writes at raw `it1280(v)` and six `it1536(v)`.
`Install.write` uses the funded signed witness and the paid transformed
child to write one physical conversion and its matching label, with the
new certificate bounded by the receiving six width. [Width deduction](signed_walk/RoundFunds.v)
and [paired write](signed_walk/Install.v).

`RoundEquation.equation` takes the earlier signed row at `Succ n`,
both earlier classifier erasures, the operand erasure at `n`, both full
substitution rows, and the two chosen receiver erasures. It constructs a
paid signed row at `n`, at any `k ≤ n`. It derives both original endpoint
scopes from the earlier signed row. The original operand scope is supplied.
The donor raw and six widths for the full substitutions and erasures have
no bound in terms of the digit. [Input rows](signed_walk/RoundInputs.v).

`RoundEquation.write` additionally takes the paired transformed child, its
price against the old child number, the label model and bounds on the old
conversion and ten written data fields. It returns a bounded new proof
number, its price against the original conversion and both receiving
rows, with the original grade. The joint table is `it1536(v)`; the
label table can be the round's `it1792(v)`. [Conversion deduction](signed_walk/RoundEquation.v).

## Typed substitution at a deleted declaration

The following deductions operate on the physical syntax of the original raw checker. The full subject and its label term can carry different replacements. The cutoff may lie under younger declarations.

- `ManuscriptPaidConversion.ConversionCase.write` reconstructs a conversion from the earlier signed equality, the operand and two classifier erasures, the two full classifier substitutions, and the paid paired child. It obtains both new classifier erasures by running full Code/Substitute, identifies their outputs in the receiver, and recovers the erased operand scope from its supplied Code row. The old raw and six widths and erased operand fit the digit `v`; each new full classifier fits `it 512 v`. The output proof fits `it 1536 v` and has credit against the old conversion at the common payload allowance `it 1088 v`. The recursive child and the eight visible fields carry the bounds in `Payment.charges`. The substitution donor can be wider than the receiver. [Deduction](paid_conversion/ConversionCase.v) · [Inputs](paid_conversion/Seed.v) · [Payment](paid_conversion/Payment.v)
- `ManuscriptPassDeletedRules.Abstraction.write` inverts the full, label and classifier substitutions. Its single recursive child is at cutoff `Succ k` in the shortened type and grade telescopes extended by the substituted annotation and its grade. Functionality identifies the common annotation and raised full replacement across the subject and product classifier. The label substitution retains both grade codes. The conclusion contains a bounded paired certificate and a charge against the old abstraction. [Deduction](deleted_rules/Abstraction.v) · [Child and receiver fields](deleted_rules/BinderInstall.v)
- `ManuscriptDeletedOperand.Selected.reuse` takes a weakened operand with a proof bounded by `c²`, the lookup invariant for the deleted slot, the actual lookup and index, and three original substitutions. It returns the same bounded witness at the substituted subject, label and classifier. `Selected.variable` builds the weakened premise with `ManuscriptOperandConstructors.Receiver.variable` for an open variable operand with an arbitrary conversion spine through one insertion. [Deduction](deleted_operand/Selected.v) · [Weakening interface](operand_weakening/compound/Receiver.v)

`ManuscriptDeletedFormation.Product.write` takes the three physical substitutions, an operand erasure and the earlier full product erasure. It selects the substituted product in the receiver and opens its component erasures at the two correct depths. Recompression bounds both component erasures for the actual formation registers. The result pays for the four-field product proof and retains the zero-sort label. The full output and successor depth fit `it 512 v`; `Formation.site` specifies the receiving WF, numerical rank rows and field bounds. [Product deduction](deleted_formation/Product.v) · [Formation write](deleted_formation/Formation.v)

### The selected occurrence of a compound operand

`ManuscriptDeletedCompound.AtBinder.write` joins Boyle’s `ManuscriptOperandWalk.Endpoint.younger` to the original substitutions and Feynman’s paid structural rewrite. Its inputs are the original operand proof `c` and label row, the three original Shift rows, the receiving WF, the deleted-slot lookup and substitutions, and the width and parent-field bounds. It constructs the insertion frame from WF. Its bounded EA formula contains one `q ≤ c²`, the paired output for `q` at the exact substituted classifier and grade, and the literal trace row `Rewrite.row TV TH credit q (CVar idx) q`. The active operand in the trace is the same proof as in the typing and label rows. [Public deduction](deleted_compound/AtBinder.v) · [Witness and parent-field price](deleted_compound/Paid.v)

`Compound.selected` accepts the arbitrary-cutoff insertion frame directly. The insertion cutoff and the deleted index can differ. `Entered.selected` accepts already funded raw and six tables and constructs the initial frame through one younger declaration. The allocated interface uses `Endpoint.width z`, for which `Endpoint.bound` proves the fixed upper bound `it 1024 z`. [Arbitrary cutoff](deleted_compound/Compound.v) · [Funded tables](deleted_compound/Entered.v) · [Width bound](operand_weakening/walk/Endpoint.v)

## Complete pass

The outer induction produces the typing and label rows at the original classifier and grade and the forward subject equation. Both selected keys fit the incoming certificate's allowance. The public endpoint discharges `Actions.preserve_positive` and `HitTyping.service (RoundBudget.funding Var)`, and exports the checker consistency deduction conditional on original source elaboration. [Proofs and replay entry points](outer/README.md)

## Replay and evidence

From the repository root, build the entry points against the pinned
dependency cache and give each fresh audit a new output directory.

```sh
p=theories/self_consistency/manuscript_step2/arithmetic_pass/preservation
DIRECT_R_JOBS=1 PTSRK_DEV_BUILD_DIR="$PWD/_build/rocq-dev-step2-receiving" \
  bash tools/check-rocq-dev.sh "$p/Frozen.vo" "$p/VariableBeta.vo" "$p/FamilyStep.vo" \
  "$p/substitution/GradeSplice.vo" "$p/substitution/RedexErasure.vo" \
  "$p/labels/LabelViews.vo" "$p/labels/Quotation.vo" \
  "$p/labels/PairedVariable.vo" "$p/labels/ZeroPass.vo" \
  "$p/lookup/BinderLookup.vo" "$p/lookup/BinderResult.vo" \
  "$p/deleted/DeletedIndex.vo" "$p/deleted/SelectedLookup.vo" \
  "$p/telescope/SurvivorLift.vo" "$p/joins/PassErasure.vo" "$p/joins/CertificateJoin.vo" \
  "$p/variables/Contexts.vo" "$p/variables/Principal.vo" "$p/variables/RoundLookup.vo" \
  "$p/outputs/ErasedOutput.vo" "$p/outputs/Retained.vo" "$p/outputs/CutBeta.vo" \
  "$p/compact/DonorLookup.vo" "$p/compact_erasure/PassCuts.vo" \
  "$p/signed_cut/ContextParent.vo" "$p/signed_cut/Midpoint.vo" "$p/signed_cut/SignedJoins.vo" \
  "$p/signed_walk/RoundEquation.vo" "$p/deleted_rules/Abstraction.vo" \
  "$p/paid_conversion/ConversionCase.vo" "$p/paid_conversion/SelectedPath.vo"
python3 "$p/verify.py" "$PWD/_build/marked-preservation-fresh"
python3 "$p/verify.py" --substitution "$PWD/_build/marked-substitution-fresh"
python3 "$p/verify.py" --labels "$PWD/_build/marked-pass-labels-fresh"
python3 "$p/verify.py" --lookup "$PWD/_build/marked-pass-lookup-fresh"
python3 "$p/verification/lookup/check-height.py" "$PWD/_build/marked-pass-lookup-height-fresh"
python3 "$p/verify.py" --deleted "$PWD/_build/marked-pass-deleted-fresh"
python3 "$p/verify.py" --integration "$PWD/_build/marked-pass-integration-fresh"
python3 "$p/verify.py" --clients "$PWD/_build/marked-pass-clients-fresh"
python3 "$p/verify.py" --compression "$PWD/_build/marked-pass-compression-fresh"
python3 "$p/verify.py" --signed-walk "$PWD/_build/marked-pass-signed-walk-fresh"
python3 "$p/verify.py" --typed-rules "$PWD/_build/marked-pass-typed-rules-fresh"
```

The core audit recursively checked 1,941 libraries and produced 18 closed
assumption reports. Its kernel context matches the pristine upstream
comparison. [Receipt](verification/core/receipt.json) and
[logs](verification/core/logs.tar.gz).

The substitution audit recursively checked 2,759 libraries and produced ten
closed assumption reports. Its kernel context matches pristine.
[Receipt](verification/substitution/receipt.json) and
[logs](verification/substitution/logs.tar.gz).

The labels audit recursively checked 1,968 libraries and produced 14 closed
assumption reports. Its kernel context also matches pristine.
[Receipt](verification/labels/receipt.json) and
[logs](verification/labels/logs.tar.gz). The [original runner](verification/labels/runner.py) matches the hash in that receipt.

The deleted-index audit checked 1,932 libraries and eight closed assumption
reports. Its kernel context matches pristine. [Receipt](verification/deleted/receipt.json)
and [logs and frozen runner](verification/deleted/logs.tar.gz).

The lookup audit checked 1,929 libraries and seven closed assumption reports.
The 343-level one-operation bound has a separate 434-library check and
one closed report. Both contexts match pristine. [Receipt](verification/lookup/receipt.json)
and [logs](verification/lookup/logs.tar.gz).


The telescope and erasure join audit checked 2,789 libraries and 18 closed reports. The deletion and pass output clients checked 2,880 libraries and 22 closed reports. The lookup recovery, erased cuts and contextual substitution clauses checked 2,456 libraries and 18 closed reports. Each candidate's kernel context matched its independently built pristine comparison. [Joins](verification/integration/receipt.json) · [Clients](verification/clients/receipt.json) · [Recovery](verification/compression/receipt.json)

The signed walk, paid conversion, abstraction and open-variable selection checked 3,067 libraries and 43 closed reports on macOS. The candidate and pristine kernel contexts matched byte for byte. The registered Dune targets for conversion and abstraction exited zero. The registered open-variable target failed when Dune remapped `ManuscriptSignedShift` under `ManuscriptProbeEntry` while compiling the operand dependency. The fresh runner compiled that same `Receiver.v` with its registered logical name before checking the consumer. [Receipt](verification/signed-walk/receipt.json) · [Candidate, pristine, Dune and diagnostic logs](verification/signed-walk/logs.tar.gz)

The product and compound-selection audit rebuilt 56 sources, closed ten assumption reports and recursively checked 3,010 libraries. The complete kernel context summary matched the 150-library pristine run at `723cf2ec` byte for byte. The shared-tree one-job Dune build of `Product.vo` exited zero. The shared-tree compound build exited one on remapped `ManuscriptSignedShift.Schedule` and `ManuscriptProbeDepth.DomainScope` dependencies. All four compound consumer modules then passed a separate one-job registered Dune build on the same proof-source bytes, with the frozen dependency objects arranged by logical theory name. The archive includes both runs and the staging script. [Receipt](verification/typed-rules/receipt.json) · [Frozen sources, proof logs and replay script](verification/typed-rules/logs.tar.gz)
