# Weakening an open six-rule operand

`ManuscriptOperandWalk.Endpoint.younger` weakens an arbitrary open operand through one younger declaration in object EA. The physical input certificate can contain any nesting of sorts, variables, products, abstractions, applications and conversions. The conclusion supplies a single new certificate for the receiving typing and label rows. Its number is at most the square of the original certificate number. [Allocated theorem](Endpoint.v) · [Bounded witness and elimination](../Result.v)

## Interface for the selected occurrence

```coq
From ManuscriptOperandWalk Require Endpoint.
From ManuscriptOperandWeakening Require Result.

(* Receiving raw, six and label models are (U,P), (T,L), (X,O). *)
Check Endpoint.younger.
Check Endpoint.bound.
Check Result.open_proof.
```

Supply the original raw and six-rule models at widths `W,V ≤ z`, the original label model, and the following data.

- The old `CertificateLabels.paired LV LH V H n D E c s h A g`.
- Three original `Shift` rows at cutoff zero, from the subject, marks and classifier `s,h,A` to the prescribed `u,v,A'`.
- The receiving six-rule WF at `Succ n, extend D C, extend E j`, with `C, j, extend D C, extend E j ≤ z`. The WF supplies the declaration evidence internally.
- A raw, six and label model of widths at least `Endpoint.width z`. The six-rule receiver is relative to that receiving raw model.

`Result.open_proof` exposes a number `q ≤ c*c` and the literal paired row at `Succ n, extend D C, extend E j, q, u, v, A', g`. The new declaration needs no separate Scope or numeral witness from the caller. `Endpoint.bound` proves `width z ≤ ArithmeticTermTowerBounds.iterate 1024 z` in EA. The fixed height is a sufficient bound. The selected-index consumer calls this exact endpoint and uses the witness on its three substituted wires. [Consumer](../../deleted_compound/AtBinder.v) · [Root construction](InitialContext.v)

## Retained binders

`Six.insert` accepts a bounded `WalkState.frame` at any object-language cutoff `k ≤ n`. The frame contains the receiving WF, its original Context row, the actual dependent telescope insertion and the numerical grade lookup map. A bounded course-of-values induction on the physical certificate dispatches its six constructors. At a retained lambda, `Binder.lift` extends both telescopes and both lookup invariants at `Succ k` inside the same models. The variable case invokes `Interior.write`. Each typing child is a strictly smaller written field. [Frame](WalkState.v) · [Induction](WalkInduction.v) · [Binder](Binder.v) · [All six cases](Six.v)

At an application the two child calls use the operator's product classifier and the operand's domain. The proof constructs the dependent result using the original substitution. At a conversion it constructs the intermediate classifier shift, both transported erasures and the signed equality before writing the parent. Parent prices are obtained from the physical fields. [Application](Application.v) · [Conversion](VariableConversion.v) · [Price](../CertificatePrice.v)

## Several newly inserted declarations

For an object-language number `d` of *new* declarations at the selected occurrence, the existing square recurrence bounds the resulting certificate code by `2^(2^(c+d))`. Applying a one-insertion theorem repeatedly would also pass its receiving width into the next call. The code bound alone supplies no small source six-rule row in that next call. [Code recurrence](../CertificatePrice.v) · [Width recurrence](../scope/SuccessiveReceivers.v)

One route is to recover the **same paired typing and label witness** from its physical fields into a fixed small raw, six and label bank at each crossing. For signed equations, `ManuscriptPhysicalSigned.Recovery.copy` already includes the hidden transitivity midpoint and pays under binders from `n + e` for physical signed key `e`. Erasures have `ManuscriptErasureLifting.Compact.same`. The remaining join is recovery of a complete six-rule typing and label row, including the two extended telescopes, WF, grade and the dependent lookup at a variable. The small source must also contain the three original shifts used by the next crossing. [Signed recovery](../../cost/signed_substitution/physical/Recovery.v) · [Erasure recovery](../../../../erasure_operations/lifting/Compact.v) · [Dependent lookup recovery](../../compact/DonorLookup.v)

A direct offset proof can use the four-field graph `Shift[k;d;t;u]` on all three wires and a common splice of length `d` for the type and grade telescopes. Existing raw deductions already lift the dependent type splice, recover the type at index `i+d` above the cutoff, and produce the new application Substitute from three offset rows. The six-rule walk would still need to fund those services, transport the grade map and WF, and construct the physical typed and marked parents. At conversion it needs a signed proof of the offset equation between the two transported erasures. [Offset syntax](../../../../../ArithmeticOffsetShiftProgram.v) · [Dependent splice and lookup](../../../../../ArithmeticTypingOffsetTransport.v) · [Application substitution](../../../../../ArithmeticTypingOffsetOperations.v) · [Erasure transport](../../../../erasure_operations/lifting/Repeated.v)

## Mac kernel check

A fresh one-job Dune build compiled all 18 walk modules against the previously verified dependency objects. All 24 marked assumption reports closed. A separate recursive kernel invocation checked the probe and 2,885 dependencies. Its context summary matched the freshly built and checked 150-library pristine `PTSrk.Ranks` baseline byte for byte. The archive records source and object hashes for all 2,684 project modules, plus the probe. [Receipt](verification/receipt.json) · [Frozen source and kernel logs](verification/mac-acceptance.tar.gz)

To link the result in a consuming Rocq library, add `ManuscriptOperandWalk` to its Dune theories and import `Endpoint`. For an incremental check from the repository root use the registered target.

```sh
p=theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/operand_weakening/walk
DIRECT_R_JOBS=1 bash tools/check-rocq-dev.sh "$p/Endpoint.vo"
```

For a source-only replay, extract the archive and run `python3 replay.py EXTRACTED FRESH_BUILD_DIR` with the pinned switch. The original acceptance ran both recursive kernels and rebuilt the changed modules and pristine baseline. The separate cold replay recipe supplies the complete frozen source tree. [Replay runner](verification/replay.py)
