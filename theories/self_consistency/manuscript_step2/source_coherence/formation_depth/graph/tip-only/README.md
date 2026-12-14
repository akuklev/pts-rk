# The replacement at a recorded cut tip

`Endpoint.from_frame` reads the existing cut tape by bounded EA induction. At crossing count `k` it recovers a decoded depth `m ≤ W + k` and the scope of the exact replacement `u` in one original table of width `C = Scoped.width W`. It also proves `u ≤ 2^(2^(W + k))`. The output numeral row is in the receiving original table at `Q`.

| Frame | Count | Destination depth code | Replacement |
| --- | --- | --- | --- |
| Active cut | `w 5` | `w 2` | `w 4` |
| Cut prefix stored by a borrowed weakening | `w 7` | `w 10` | `w 12` |

Both cases use the original seed numeral and scope, the frame geometry, original model, and the actual frame trace. The active cut takes `w 5 ≤ W`. The borrowed frame already contains its count bound. The receiving models and numerical guards are precisely `Step.tables e R`, including `shift_limit C ≤ Q` and `CutSpine.word e ≤ Q`. Each step reads the recorded shift and identifies the preceding digit and depth numeral by functionality.

`Endpoint.synthesis_price` proves that `ArithmeticRawSubstitutionModelSyntax.target C` fits `iterate Endpoint.stages W`. Rocq evaluated the closed height expression to **166**. Thus a source reserve `iterate 166 W ≤ b` funds this part of hidden-product synthesis. The transformed-context bound `extend D′ A′ ≤ b` and alignment of the auxiliary offset models remain separate obligations.

Direct isolated Rocq compilation used read-only dependency objects and wrote the five compiled units to the scratch namespace. The exact commands, exits, compiler logs, and the separate height evaluation are archived in [the incremental receipt](incremental-receipt.tar.gz).
