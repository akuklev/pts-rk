# Conversion through a deleted declaration

`ManuscriptDeletionConversion.Bank.deduct` fills the conversion argument of `ManuscriptDeletionWalk.Walk.run` at arbitrary deletion cutoff and grade. The proof uses the physical conversion child, its two classifier erasures and its signed equality. The three receiving tables share the new proof number `CConversion[C;F;q;r]`, where `q` comes from the child induction and `r` is the renewed fourth field. The signed field uses trace key zero, which fits the square of every active operand key. [Handler](Bank.v) · [Installation](Assemble.v) · [Walk.run probe](verification/Probe.v.in)

The source conversion does not store a deleted copy of its child classifier. `Hidden.compute` reads the child typing, recovers its classifier scope and the operand scope, and computes that cut in the compact raw donor. It also recomputes the visible classifier cut and identifies it with the supplied output by cross-model substitution functionality. Thus both full outputs fit the same donor width. `CutCodes.choose` computes an erased substitution and a receiving Code row on one output. Applying it to both classifiers lets `Renew.fields` transport the physical signed proof between those exact outputs. [Classifier cuts](Hidden.v) · [Endpoint Code](CutCodes.v) · [Signed field](Renew.v)

## Funding

Write `it j v` for the j-fold exponential and `Q(i)` for the double exponential. From the walk's existing models, `Bank.allocate` installs scope and substitution donors at `it 320 v` and `it 832 v`. It preserves slots 0 through 25. The raw, six, label and trace receivers remain the caller's. Internally it uses the standard signed window's temporary trace table to derive its numerical resource projections. The exported trace uses slots 23 and 24. [Allocation and exact inequalities](Bank.v)

| Quantity | Sufficient bound |
| --- | --- |
| Source six and raw widths | Both at most `v` |
| Receiving raw and six widths | At least `it 1280 v` and `it 1536 v`, respectively |
| Payload `p20` | At least `it 1088 v` |
| Common trace width `p23` | At least `it 256 p20` |
| Common six width `p14` | Also at least `it 288 p20` |

Both compacted classifier outputs fit the raw receiver at `it 1122 v` under these bounds. At each conversion the remaining service `Bank.operand S` supplies the actual six erasure `Code[n;u;z]` of the full active operand, with `u ≤ Q(v + Succ p0)` and `z ≤ Q(v + n)`. The paired operand already in the request supplies a certificate label. Recovering a suitably bounded erasure for every active operand on the positive pass, and funding the prescribed widths for its processed source, remain open. [Operand contract and handler](Bank.v)

The local single-job check compiled the six units and applied the handler directly to `Walk.run`. The receipt records the compiler invocations, hashes and the scope of the kernel check. [Verification receipt](verification/receipt.json)

### Retained operand under a binder

`OperandDonor.advance` takes the actual raw `Shift[k;t;u]` from any original model, with `k ≤ n ≤ p0`. It keeps a single donor through the binder and returns the erased shift and the new `Code[n+1;u;y′]`. Both the full and erased operands fit `Q(v+n)` on entry. Their respective square bounds pay `Q(v+n+1)` on return. The proof applies at every grade, including when a converted lambda supplies the operand. `OperandDonor.at_site` transports that Code to the two receiving tables and supplies the exact `Bank.live` fields. `Bank.ready` pays the fixed donor width at both receivers. [Proof](OperandDonor.v)

To start this induction, `seed` takes an actual operand Code in a six table of width at most `v`, the corresponding raw and six models, the fixed donor models, and `n ≤ Succ p0`. The two size bounds follow from the physical Code row. For an arbitrary paired operand the initial Code remains open. Its paired label describes the typing certificate, and a context-extension Code describes the declaration. Neither row supplies the erasure of an arbitrary operand. The incremental compiler exited 0, with closed assumption reports for `advance` and `at_site`. [Compiler receipt](verification/operand-donor/receipt.json) · [Compiler log](verification/operand-donor/compile.log)
