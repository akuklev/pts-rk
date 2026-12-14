# The lifted operand at an original application or β rule

`Endpoint.from_layout` consumes the rule 6 or rule 11 guard, its active cut frame at the actual source label, the two original root depth numerals, and the original operand scope. At crossing count `w 5` it recovers the destination depth `base + w 5` and scope of the exact operand `w 4`. The two source rules use the same theorem. The `from_frame` variant accepts the equality between the rule's depth code and the frame's depth code directly.

The continuation receives two original models and three terms `A,B,l`. In the second model, `l` is the recorded shift by one of the current operand. The domain, family under the binder, and entire product have actual `Substitute` rows, with whole output `Π A.B`. The source of the family uses `Succ(w 5)` and the same `l`. Both models scope the current operand. The record and projection names are in [Rows.v](Rows.v).

For original width `W`, the first model has width `C = Scoped.width W + invoke Scope [W; Π W.W]`. The second has width `P = ArithmeticRawSubstitutionModelSyntax.target C`. The deduction allocates both tables and the intermediate scope table. `Board.prices` bounds `P` and the shift reserve by `iterate Board.stages W`. Rocq evaluates `Board.stages` to 168. `Reserve.at_schedule` pays the required reserve from the joint 1024-stage source allowance. [Board.v](Board.v) · [Reserve.v](Reserve.v)

`Prefix.borrowed` reads the earlier cut tape of a borrowed weakening frame. It returns the original numeral at `w 10` and a scoped, priced `w 12` in the allocated compact table. Its crossing count is `w 7`. The offset action on the active weakening tape is a separate operation. [Prefix.v](Prefix.v)

The private receiving objects are in `_build/dec2-cut-scope-registered`. The serialized single-job compilation and focused kernel comparison are recorded in [verification/receipt.json](verification/receipt.json).
