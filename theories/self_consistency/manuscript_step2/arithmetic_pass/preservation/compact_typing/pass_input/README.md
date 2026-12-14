# Processed pass inputs

The registered Rocq library is `ManuscriptCompactPassInput`. Write `Q(v) = 2^(2^v)`. All inequalities below are deductions in object EA.

| Declaration | Inputs | Deduction |
| --- | --- | --- |
| `Wires.from_row` | Both original input scopes at width `z`, an actual pass row, its pass and original service models | Both processed wires are at most `Q(z)`. The degree, pass width and service width are arbitrary. |
| `HitOperand.wire` | A literal `HitTyping.site`, its models, and a six typing of the processed operand `U` at the site's depth | `U ≤ Q(e 12)` where `e 12` is the entering six width. |
| `HitOperand.price` | The same site and typing, plus the round funding formula | `16(U+1) ≤ Seed.base(e 20)` where `e 20` is the entering tape digit. |
| `Seed.height` | Any digit `v` | `Seed.base(v) = Q(v+1) ≤ 2^(2^(2^v))`. |
| `Seed.erased` | The scoped pass, `z ≤ v`, and an accepted six Code row for the processed full wire at depth `n` | The literal erased output is at most `Q(Seed.base(v)+n)`. |

`InputMass.bound` proves that every structural node-count row on input `s` has count `i` with `2^i ≤ s`. The pass mass theorem therefore bounds the processed node count by `s`. The input Scope address pays for the surviving sort payloads, depth and node count in the raw code estimate.

At a hit, the incoming operand's seven-field Rule address covers its two-field Scope address. `TypedWire.priced` reconstructs the incoming and processed subject scopes in scratch and measures the literal operand pass. The processed typing may use any joint six and raw models, classifier, grade, and certificate. Its table widths and certificate do not enter the price. The caller still supplies that processed typing. The checked erasure allowance uses the rebased digit.

The downstream donor is `ManuscriptCompactDonor.Hit.from_site`. It selects the actual operand erasure at the site. Its final numeric premise follows by setting register 30 to `Seed.base(e 20)`. [Donor consumer](../donor/Hit.v)

The focused local kernel check, source and object hashes, exact commands, and comparison with the existing pristine context are recorded in the receipt. [Receipt](verification/receipt.json)
