# Original application and β under a measured cut

The literal application and β guards and their physical child requests have checked constructors for arbitrary dependent families. The general replay still needs a uniform way to fund the current lifted replacement and the transformed extended context along its tape. The statements below use object-EA derivations throughout.

| Declaration | Inputs and conclusion |
| --- | --- |
| `CutAppBase.root` | From the original operand and family trees and `W ≤ b`, certifies the initial five fields. |
| `CutAppTips.certified` | From `CutFrames.geometry e`, `CutBranches.setup e` and `CutFrames.traces mode e w tape seed`, certifies `tip w`. The two donor-side fields fit `W` and all five fields fit `b`, including at a borrowed weakening root. |
| `CutAppView.read` | From `CutFrames.syntax mode e w (RuleGraph.label tag a) y`, identifies the source context fields and receiver label, and extracts the visible subject and classifier actions. At β it also extracts the distinct action on the contractum. Both modes are supported. |
| `CutAppHidden.product` | Takes the old rule guard at `C`, a model at `P`, the product scope call fitting `C`, `target C ≤ P`, old depth equal to `Succ n`, `k ≤ n` and the replacement's scope at `C`. Returns the transformed product and original substitution rows for the whole product, its domain, and its body at `Succ k`, plus `Shift[0;z;l]`. The product and the lifted replacement each fit `P`. |
| `CutAppGuards.cut` | Takes the old guard, the source and receiving original models, cutoff and replacement scope, the replacement lift, primitive actions on the syntax fields and visible outputs, and receiving depth/context rows. With `scope_limit C ≤ Q`, `shift_limit C ≤ Q`, `iterate 153 b ≤ Q`, and `n,u′,B′ ≤ b` (also `t′ ≤ b` at β), it constructs the full original guard. At β it produces both `Substitute[0;u′;B′;U′]` and `Substitute[0;u′;t′;r′]`. |
| `CutAppOffset.weak` | From an old guard at `W`, a funded original offset-substitution setup, `scope_limit W ≤ source_bound P`, cutoff and amount bounds, actual offset actions, and receiving depth/context rows, constructs the full original guard at the setup's target. It derives the scopes of the original substitution results from the old guard. |
| `CutAppChildren.application` | Builds the two `CutBranches.port`s selected by `nth_error (RuleGraph.kids application fresh) i`, using the actual original child at that same index. Inputs include the common frame, its first thirteen field bounds, tape fit, small fresh registers, original children, and the function, whole-product, operand, and domain actions. The seed proof and height are shared. |
| `CutAppDescent.descend`, `CutAppBeta.children` | From the outer trace, original β children, two pairs of depth numerals, domain action, and a genuine lift (or constant weakening amount), writes the binder digit. The extended source context and depth bounds come from child 1. The target context and lifted replacement must fit `b`. Given the outer/inner field and tape bounds, surviving grade actions, other primitive actions, and small fresh registers, constructs all four ports in order. The family and body use the identical new tape. |

The full signatures, including all numerical and model arguments, are in [statements.v.txt](statements.v.txt). The graph sources are in [the registered library](../../../../../../../theories/self_consistency/manuscript_step2/source_coherence/formation_depth/graph).

## Remaining funding

To use the hidden-product constructor within `CutPlan.Replay`, its synthesis width `P` must fit the register budget `b`. The repaired tip certificate supplies `z ≤ b`. It does not by itself construct a smaller raw model at `C` containing `Scope[n;z]` with `ArithmeticRawSubstitutionModelSyntax.target C ≤ P ≤ b`. The β descent additionally needs `extend D′ A′ ≤ b`. Deriving these from the original operand and all preceding binder digits would complete the missing funding step. The offset service also needs its funded auxiliary models aligned with the actual frame's offset graph. A bound on the number of replay levels alone does not provide these deductions.

The two guard constructors and six child ports introduce no change to the checked height recurrence. The existing conditional family endpoint has cap `q + (2 + q)h` for operand code `q` and family height `h`. Specialization to height at most the original application code still depends on `CutFrames.primitive X` and the measured operator regularity input of `CutApplication.original`.

## Verification

The receipt records local incremental compilation in the pinned macOS Rocq environment. The compiler transcripts include exact commands, exit codes, times, and assumption reports. The unchanged parent-owned `CutInitial.v` was checked against the strengthened frame. See [result.json](result.json) and [the compiler transcripts](incremental-logs.tar.gz).

The first time-limited registered build exited 124 after 91 seconds. The retry reused the cache and completed in 44 seconds with exit 0. A separate local consumer then loaded the registered objects and printed eleven closed assumption reports. [Consumer output](registered-probe.txt)
