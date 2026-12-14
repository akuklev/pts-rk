# Operand weakening in the six-rule table

The selected-index consumer needs one physical proof for both the receiving typing judgment and its label row. The input carries a proof number `c`, subject `u`, marks `v`, classifier `A` and grade `g`. Inserting a declaration `C` of grade `j` at index zero asks for a proof in the telescopes `extend D C` and `extend E j` at depth `Succ n`. The three output wires are specified by actual original Shift rows. [Receiver interface](compound/Receiver.v) · [Bounded result](Result.v)

The complete open-operand deduction now handles **all six constructors**, including conversions. `ManuscriptOperandWalk.Endpoint.younger` constructs a shared receiving certificate bounded by the square of the incoming certificate. The earlier special cases and their original receipt follow below. [Complete theorem and receiver](walk/README.md)

## Earlier checked cases

- **Open variable, arbitrary certificate.** `ManuscriptOperandConstructors.Receiver.variable` takes all three Shift rows in the caller's original model. It accepts arbitrary input marks and every conversion spine with variable subject. The bounded existential contains a physical proof at most `c*c`. It preserves the grade through each conversion, constructs both shifted Church erasures and produces a new signed equality proof. The term-side lookup uses the actual shifted classifier. The grade-side lookup increments the numerical index. [Allocated endpoint](compound/Receiver.v) · [Bounded induction](VariableSpine.v) · [Conversion step](Conversion.v)
- **Any closed operand through the first younger declaration.** `ManuscriptOperandConstructors.Closed.weaken` accepts all six proof constructors in the empty source telescope. It returns the identical proof number, subject, marks, classifier and grade in the supplied well-formed one-entry telescope. The declaration and grade may vary. Its hypotheses include the probe telescope resources, a serialization of the receiving type telescope and the two displayed size inequalities. [Closed operand](compound/Closed.v)
- **Dependent constructor steps.** `Abstraction.write` uses the actual shifted proof of the body in both extended telescopes. `Application.write` uses both shifted physical child proofs and the source Substitute row, constructs the destination Substitute row and installs the dependent elimination. Each written parent costs at most the square of its input proof. `UnderBinder.newest` and `UnderBinder.older` recover the target type lookup by completing the square of two original shifts. Their recursive prefix lookup can live in the same receiving raw table as the new conclusion. [Abstraction](compound/Abstraction.v) · [Application](compound/Application.v) · [Lookup under a binder](compound/UnderBinder.v)

## Original scope and the hidden classifier

`ManuscriptOperandScope.Classifier.scope` derives both original rows `Scope[n;u]` and `Scope[n;A]` from every six-rule typing certificate in the funded source model. `Classifier.shifted` supplies the actual witness `A'`, its original row `Shift[k;A;A']` and its receiving scope at `Succ n` for every `k ≤ n`. The dependent-application case projects the bare codomain from the operator's original scope. It transports scope along the actual Substitute row and recovers the result in the smaller model using its own physical fields. The internal induction uses one fixed collection of models at all depths. `Telescope.from_typing` recovers the original `Context[n;D]` row independently. [Classifier interface](scope/Classifier.v) · [Six-rule induction](scope/Source.v) · [Context recovery](scope/Telescope.v)

## Receiver choice and the depth limit

For the allocated variable theorem, bound the two incoming widths and the visible context fields by `z`. Supply raw, six-rule and label receivers of widths at least `ManuscriptErasureShift.Carrier.receiver z`, which is `iterate 832 z`. The receiver must contain the raw code of the new declaration and its six-rule well-formed extended telescope. The two intermediate original models are allocated inside the proof. `VariableEndpoint.weaken` accepts already funded banks and the three shifts in the intermediate shift model. Its bounded result can be opened with `Result.open_proof` and passed as the paired premise to `ManuscriptPassDeleted.DeletedIndex.selected`. [Funded endpoint](VariableEndpoint.v) · [Allocation](compound/Receiver.v)

For physical certificates, a sequence of square-bounded rewrites can use the single allowance `2^(2^(b+b))` when the initial certificate and number of crossings are both bounded by `b`. The deduction `CertificatePrice.crossing` is quantified over the object-language crossing index. [Certificate bounds](CertificatePrice.v)

Directly repeating the existing funded service consumes at least 512 exponential levels of six-rule width per crossing. For each external count `d`, `SuccessiveReceivers.chain` derives `iterate (512*d) root ≤ next_source_width` if every output width feeds into the following source. For every fixed EA price term and parameter assignment bounded by the root, `exceeds_term` proves strict excess once `512*d` exceeds the term's syntactic height. These hypotheses describe a particular way of chaining receivers. They leave simultaneous multi-cutoff rewriting and recovery from physical fields open. [Receiver lower bound](scope/SuccessiveReceivers.v)

## Telescope insertion at an arbitrary cutoff

`ManuscriptOperandInsertion.Grades.initial` derives a bounded grade-lookup map when the new declaration is inserted. `Grades.lift` extends both grade telescopes at a retained binder in the same receiving six-rule table. `Grades.use` takes an old grade lookup and the actual arithmetic `bump k i j` and returns the same grade at index `j`. [Grade map](telescope/Grades.v)

`InsertionBank.allocate` constructs two bounded table codes from the receiving six-rule WF row and physical bounds on the source depth, type telescope and new declaration. The first code licenses the root insertion. The second is a least context-insertion table with that root. Each actual shifted annotation extends its path below a binder. `TypeLookup.read` uses the path, the two original Context rows and a classifier Shift to transport an old dependent lookup to the bumped index. Every retained binder uses the original allocated table codes. [Allocation](telescope/InsertionBank.v) · [Dependent lookups](telescope/TypeLookup.v)

At a retained lambda, `Entered.lift` opens the actual source `ctx_cons` to obtain the erasure of its annotation. It constructs a shifted erasure, writes the receiving six-rule WF row and returns the original Context row for the same extended type telescope. `RecoveredRead.lookup` uses that Context row and allocates a temporary original model to transport the lookup. It recovers the result in slots 8 and 9, the precise raw table read by the receiving CVar. `Interior.write` joins this type lookup with the bumped grade lookup and writes the actual square-bounded paired variable proof. [Entering the lambda](telescope/Entered.v) · [Returning the lookup](telescope/RecoveredRead.v) · [Writing CVar](telescope/Interior.v)

For one traversal, `TelescopePrice` starts with destination telescope codes bounded by `z`. Each retained binder charges its source annotation and numerical grade against `z`; the original Shift polynomial then bounds the shifted annotation by `z*z`. At every source depth bounded by `z`, both destination telescope codes fit the single term `ContextSize.ceiling (z*z)`. This bound covers the physical fields needed to price the new Context and WF addresses. [Telescope price](telescope/TelescopePrice.v)

## Remaining proof and integration

The bounded traversal now uses the same two telescope invariants and fixed receivers for all six physical constructors. Its allocated endpoint takes the original three Shift rows and the receiving WF. For arbitrarily many *inserted* declarations in the deleted-telescope induction, a fixed-width multi-declaration transport or a physical recovery of the incoming paired six-rule certificate is still needed. [Complete one-insertion deduction and remaining interface](walk/README.md)

The four libraries in the earlier receipt are `ManuscriptOperandWeakening`, `ManuscriptOperandConstructors`, `ManuscriptOperandScope` and `ManuscriptOperandInsertion`. For the selected-index case, open `Receiver.variable` with `Result.open_proof`. Its continuation receives the physical proof number, its square bound and the single paired row required by `DeletedIndex.selected`. The height-`832` receiver requires the two incoming widths and the fields `Succ n, D, E, C, j, g, extend D C, extend E j` to fit `z`.

```coq
From ManuscriptOperandConstructors Require Receiver Closed.
From ManuscriptOperandWeakening Require Result.
From ManuscriptOperandInsertion Require InsertionBank Entered Interior TelescopePrice.
```

An incremental check from the repository root builds the variable endpoint, the two retained-binder steps and their telescope price.

```sh
p=theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/operand_weakening
DIRECT_R_JOBS=1 bash tools/check-rocq-dev.sh "$p/compound/Receiver.vo" \
  "$p/telescope/Entered.vo" "$p/telescope/Interior.vo" "$p/telescope/TelescopePrice.vo"
```

## Mac acceptance

Rocq 9.2 closed all 42 marked assumption reports across the 35 proof sources. One recursive kernel invocation checked both audit roots and all 2,876 libraries. Its context summary matched the 150-library pristine `PTSrk.Ranks` run byte for byte. The registered builds used frozen dependency objects. The archive identifies the source and object of each of the 2,673 project modules loaded by the kernel and includes their sources, the assumption reports, the command logs and the pristine comparison. [Receipt](verification/receipt.json) · [Frozen sources and logs](verification/mac-acceptance.tar.gz)

The separate one-job cold replay recipe takes a fresh output directory. Its dependency selection was checked against the frozen inventory. [Replay script](verification/replay.py)
