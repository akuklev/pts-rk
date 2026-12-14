# Positive outer pass on abstractions, conversions and frozen terms

The five handlers below inhabit `ManuscriptOuterWalk.Rules.positive` for their respective physical typing instructions. They take the scheduled models, funding, bounded induction hypothesis, incoming typing and label pair, pass, two premise vectors and a positive contraction count.

| Original typing instruction | Handler | Use of the original certificate |
| --- | --- | --- |
| `intro_lam` | `Lambda.abstraction` | Reads the child at slot 5 under the extended type and grade telescopes. Writes the processed abstraction at its original dependent product and grade. |
| `conversion` | `Atomic.conversion` | Reads the child at slot 2. Copies the two classifier erasures and their signed proof, and reuses the child's forward subject edge. |
| `ax_sort`, `ax_var`, `ax_pi` | `Atomic.sort`, `Atomic.variable`, `Atomic.product` | The physical pass has zero count on these heads, which contradicts the handler's positive count. |

For a lambda, `Code.literal` identifies each full term's erasure with the lambda on the closed dummy annotation and the corresponding child erasure. `Lift.run` selects a signed proof under that binder and copies its exact key back to the receiving six table. With entering digit `v`, old child certificate `p`, and `h = Composition.weight v p`, its bound is `Q(9 + 16h + 24)`. `Price.lifted` pays this bound from the old abstraction. `Price.abstraction` pays the new typing key from the same abstraction. The published `Answer.result` carries both tickets and the actual pass outputs. [Lambda handler](Lambda.v) · [Certificate and edge join](LambdaJoin.v) · [Price bounds](Price.v)

The focused check ran with the pinned Rocq switch and one compiler job. The receipt records the public type probe, compiler commands, artifact hashes and direct kernel checks. [Receipt](verification/receipt.json)
