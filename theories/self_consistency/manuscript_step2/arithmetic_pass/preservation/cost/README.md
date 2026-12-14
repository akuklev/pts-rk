# Certificate growth on a positive pass

The output proof number fits the existing 2048-position slot for the structural construction below, at arbitrary binder depth. The calculation includes the proof carried inside a conversion. The outstanding typing construction must choose actual raw fields and a signed witness that satisfy the bounds. [Slot.fired and Slot.next_digit](Slot.v)

## Repeated binder lifting

Write `Q(t) = 2^(2^t)`. Suppose the processed operator contains a body of code at most `Q(h)`, the processed operand is at most `Q(d)`, and all inserted raw payloads are at most a common `B ≤ Q(d)`. Each descent may carry a fresh operand proof at most the square of the one at its parent. A fork can use independent copies in its two children. For every accepted structural rewrite of that body, object EA proves that the result is at most **`Q(d + 8h)`**. The induction ranges over the literal old code in EA, including internally quantified depths. [Nested.accepted](Nested.v) · [Rewrite program](Rewrite.v)

Squaring a lifted operand uses one unit of the exponent parameter because `Q(d + 1) = Q(d)²`. Descending a physical pair recovers one unit from the source parameter. Returning through the pair costs at most seven units after its children are rebuilt. This gives the exact allowance of eight in the recurrence. The shift calculation covers both small encoded natural increments of a six-rule variable certificate. Shape-preserving constructors accept the squared bound on their corresponding fields. The original raw shift and the existing signed-equation shift supply square bounds for their respective witnesses. [Double](Double.v) · [ShiftCost.variable and certificate](ShiftCost.v) · [Original raw shift](../../../../ArithmeticShiftPolynomial.v) · [Signed-equation shift](../../../probe_entry/signed_shift/Endpoint.v)

The four structural operations copy a field, insert a bounded raw field, select the current operand, or rebuild a physical pair. Given the chosen operation, its guard, its actual child rows and the exponent allowances above, `TraceBuild.write` derives both the parent row and its price in one supplied table. For receiving raw width `W`, the theorem requires `Q(d+8h) ≤ iterate 32 W` and table width at least `iterate 256 W`. It derives the parent call address, including both output fields of a fork, before inserting the row. [TraceBuild.write](TraceBuild.v)

## Nested positive hits and conversions

Let `p,q` be the last two physical proof slots of the old application `CApplication[i;j;A;T;f;u;p;q]`, with code `c`. EA proves `(q+1) + 8(p+1) ≤ c+1`. Use `ticket(B,x,y)` for the bound `y ≤ Q((B+9)(x+1))`. Give the processed operator and operand tickets against `p` and `q` respectively. The binder body only needs to sit below the **processed** operator proof number. A structural substitution on that body earns a ticket against the **original application** `c`. The same multiplier survives subsequent enclosing hits. [Composition.sibling_mass and fired](Composition.v)

Every ordinary constructor with at most eight fields preserves the same ticket under reconstruction. Changed raw fields may use the common bound `B`. At `CConversion[A;T;p;e]` the rebuilt typing child can charge its ticket to `p` and the rebuilt signed witness can separately charge its ticket to `e`. In the numerical write, both are proof registers. The real six-rule write needs the actual child, both endpoint erasures and the new signed `Tree` in the receiving six table. The label write uses the identical new proof number. [Renewal.rebuild and conversion](Renewal.v) · [Conversion.write](Conversion.v) · [Writes.numbered](Writes.v)

## One pass digit

Let `v` be the incoming digit, `W = iterate 1280 v`, and let the old proof fit `v`. The raw-field budget and the two child label codes must fit `W`. The following bounds are in levels above `v`. [Room](../../rounds/propagation/Room.v) · [Slot](Slot.v)

| Quantity | Checked bound |
| --- | ---: |
| New certificate number | 1312 |
| Six-rule receiver width, including its actual head call | 1536 |
| Label receiver width, including its actual row address | 1792 |
| Both numerical receiver table capacities and the new proof | Next digit, at 2048 |

The current generic operand donor uses stride 832 and requests horizon `base + 832 V` for source six width `V`. Three such strides cost 2496 positions. Its present horizon therefore cannot give a uniform one-slot schedule. The calculation above supplies an elementary upper bound on a structurally chosen certificate; the donor’s allocation bound provides no lower bound on the necessary proof number. [OperandDonor.next](../../../erasure_operations/substitute/core/OperandDonor.v) · [Descent.enter](../../../erasure_operations/substitute/core/Descent.v)

## Remaining hit obligation

On the actual processed operator and operand with their physical certificates, construct the typed substitution and a compatible structural rewrite in the common receivers. At a selected occurrence the lifted proof must type the shifted operand; its number at each lift must satisfy the one-step square guard. Newly written raw fields, including conversion endpoints, must fit the common raw allowance. For an ordinary nonfiring conversion, a ticket against the old equality proof pays the signed field. Inside the processed body of a hit, the substitution on that signed field must also admit the local rewrite trace, unless the new field already fits the common raw allowance and can use the payload rule. A ticket against the numerical value of an already processed equality proof alone does not construct this trace. The actual signed row must hold in both cases. These hypotheses describe individual service calls, local sizes and child certificates. An arbitrary proof of the same judgment need not have the specified size. The six-rule/label head writes and the next-digit prices are already derived. [Trace construction](TraceBuild.v) · [Real row installation](Writes.v) · [Slot endpoint](Slot.v)

All fifteen marked assumption reports closed for the freshly compiled cost library. [Verification](verification/README.md)

For the processed-body case, `Constructors.signed` builds the trace for each literal signed equation or contextual step constructor. `Constructors.typing` builds the trace for all six certificate layouts. Each needs only its newly bounded raw fields and the traces of its immediate physical proof children. A recursive child may use a lifted operand with the square bound. `Funding.descend` supplies its exponent allowances from the parent physical pair and `Funding.table` constructs the scratch trace receiver at the existing six width. This reduces trace construction to local cases of the semantic induction. [Signed and typed constructors](shells/Constructors.v) · [Recursive funding](shells/Funding.v) · [Verification](shells/verification/README.md)
