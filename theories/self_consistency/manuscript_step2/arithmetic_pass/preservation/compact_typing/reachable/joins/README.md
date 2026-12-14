# Reachable application and conversion

`AppJoin.deduct` and `ConvJoin.deduct` handle the two same-depth recursive instructions of the deletion walk. Each has type

```coq
forall R C, Same.step R -> Same.live R C k ->
  Driver.branch R (Walk.setup (Six.setup C)) k
```

Here `k` is respectively `elim_app` or `conversion`. The physical instruction supplies the recursive rows, its original guards and the guarded induction hypothesis at each typing child.

| Call | Certificate slot | What the handler constructs |
|---|---:|---|
| Application operator | 6 | A guarded request at the substituted product classifier |
| Application argument | 7 | A guarded request at the substituted domain |
| Conversion typing child | 2 | A guarded request at the actual substituted hidden classifier |

`Same.field` proves strict descent from the literal slot. It calls `Call.with_credit`, obtains the child's two credits, proves its guard at those exact register values and invokes `Request.invoke`. The original depth and contexts agree in physical fields 1 through 3. Request registers 1 through 9 retain the operand, cutoff, shortened contexts and operand certificate.

`Same.step` takes these field equalities, strict descent, the funded child inputs and the parent guard. `Same.live` opens the active operand at the guarded parent. These are the two interfaces for the chosen reachability formula. The application handler constructs both child answers and calls the existing physical join. Conversion computes the classifier with `Hidden.compute`, renews the signed proof from its actual old field and writes it beside the new typing proof.

The local single-job compile reported five closed declarations in the three new modules. The existing public application, conversion and six-rule entry points also compiled after extracting the call sites. The [incremental receipt](verification/receipt.json) gives the checked source and object hashes. The integration worker owns the combined registered and recursive acceptance.
