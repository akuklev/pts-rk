# Pricing the physical label tree and deletion outputs

Write $Q(h)=2^{2^h}$ and $H(h)=64(h+1)$. `Marks.bound` takes a literal certificate-label row, its model, and a certificate at most $Q(h)$. It derives a label at most $Q(H(h))$. Each recursive call uses the actual child certificate in the opened physical node. `Subject.bound` derives a subject at most $Q(h+64)$ from any six-rule typing certificate at most $Q(h)$. A conversion inherits its child's subject.

`Outputs.from_fields` supplies the seven fields of Heisenberg's `Ledger.inputs` from two paired rows, the operand key at height $d$, the body key at height $h$ and its written family at height $h$. `Outputs.from_principal` gets the latter two bounds from slots 5 and 4 of the principal abstraction. The separate `ManuscriptPricedLabelGeneration.Generated.inputs` reads these prices directly from the opened physical `Result.rows` of priced generation.

`Outputs.from_cuts` prices the three actual body, label and classifier substitutions, in an independently supplied original table. `Outputs.from_link` consumes the flag-one link and the sort, variable or product leaf certificate shape. It returns a genuine paired result, its rewrite trace and selected certificate. Its three output wires fit $Q(H(d)+8H(h))$ and its chosen proof fits $Q(H(d)+16H(h))$. The receiver widths occur only in the model and row premises.

The seven closed assumption reports were obtained with one compiler at a time in the [incremental verification receipt](verification/receipt.json).
