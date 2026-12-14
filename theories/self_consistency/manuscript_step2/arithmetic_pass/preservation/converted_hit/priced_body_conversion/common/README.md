# A priced conversion on a substituted body

`Common.from_pairs` takes the original paired body with physical certificate `CConversion[A; B; oldChild; e]`, its paired operand, and a selected substituted child. The latter supplies a proof number `c` at classifier `T` and the raw row `Substitute[0; u; A; T]`. The source and child may occupy independent model triples. [Entry theorem](Common.v)

EA generates `Y` with `Substitute[0; u; B; Y]`. It constructs the operand’s `Code` row from its typing, copies the physical conversion and both classifier cuts to one donor, then uses the signed classifier equation from that conversion. The donor width is the sum of the two cut-table widths and the operand erasure capacity. [Donor construction](Donor.v)

The continuation receives one model containing the target family cut and the paired judgment at `Y`, with the same substituted subject, labels and grade as the child. Its selected conversion key is `Shell.key T Y c p`, where `p ≤ Family.price (Cost.digits h)`. The operand and old conversion must fit `Q(h)`, and the selected child key must fit `Q(ch)`. The returned `Cost.bound` gives the parent key a bound of `Q(Shell.height(max(ch, Cost.side h)))` through the two object-arithmetic order cases. The final model copy preserves both selected proof numbers. [Continuation](Return.v)

Three one-job local compilations produced closed assumption reports for `Donor.with_rows`, `Return.consume`, and `Common.from_pairs`. The archive contains the compiled sources, exact commands and logs. [Local receipt](verification/receipt.json)

The checked leaf consumer supplies the inner pair and classifier cut from a firing link for one conversion around a sort, variable or product certificate. Its remaining numerical inputs are the leaf ledger and bounds on the operand and old conversion. [Leaf.from_link](../leaf/Leaf.v)
