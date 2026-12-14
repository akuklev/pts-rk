# Depth weakening in the six-rule model

Adding the oldest variable changes the scope depth from `n` to `Succ n`. The following three EA deductions replay the actual source row with identical terms, erasure output and certificate. Each accepts arbitrary source and receiving models. [Public declarations](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/DepthEndpoint.v)

```coq
From ManuscriptProbeDepth Require DepthEndpoint.
```

| Declaration | Input at six-model width V | Output at six-model width T |
| --- | --- | --- |
| `DepthEndpoint.code` | `Code[n;t;y]` | `Code[Succ n;t;y]` |
| `DepthEndpoint.step` | `Context[n;c;x;y]` | `Context[Succ n;c;x;y]` |
| `DepthEndpoint.signed` | `Tree[n;c;x;y]` | `Tree[Succ n;c;x;y]` |

The common prefix is `G V H W R T S U P src raw dest_raw dest raw_room six_room`, followed by the input fields and the incoming row. Source rows are `derives G (fact H (Succ V) op fields)`, and output rows are `derives G (fact S (Succ T) op fields')`. The six premises are deductions in the same EA context.

```text
src       TypingProgram.model V R (Succ W) H
raw       model W R (Succ W)
dest_raw  model U P (Succ U)
dest      TypingProgram.model T P (Succ U) S
raw_room  DepthRoom.width W ≤ U
six_room  DepthRoom.width V ≤ T
```

The receiver width is the fixed polynomial `width(v) = pair_term (numeral 32) (tuple_term (repeat (Succ v) 4))`. The original raw and six-model tables may both change. For every source head, the incoming call bounds all its fields. Increasing the first field by one therefore pays for the new call at this width. The inspector recovers the written variable guard and all physical register bounds. The writer transfers original `Natural`, `Shift` and `Substitute` rows to the raw receiver and uses `ArithmeticScopeWeakening.scope_weaken` for the affected `Scope` rows. [Receiver bounds](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/DepthRoom.v) · [Row inspection](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/DepthView.v) · [Row replay](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/DepthInstall.v)

The bounded EA induction descends on the tagged input term in all five erasure clauses and on the physical step or signed certificate in all eleven equation clauses. In the product erasure case the domain lies inside the tag's left application, and the codomain is the right child. Under a binder a source child at `Succ n` is replayed at `Succ (Succ n)` in the same receiving tables. Signed transitivity replays both children at the original shared midpoint. [Child inequalities](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/DepthCalls.v) · [Bounded induction](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/DepthInduction.v)

## Raw domain for telescope insertion

`DomainScope.scope G V H W R U P src raw dest include_raw room n t y input` takes an actual six-model `Code[n;t;y]` row and derives the original raw `Scope[n;t]` at `P,Succ U`. It requires the source six model, the source original model, the receiving original model, `W ≤ U` and `invoke Scope [V;V] ≤ U`. It reads the actual numeric annotations and variable index from the erasure's original premises. For a tagged product it builds the scopes of the two sort annotations and both applications on the left, then installs the original product scope with the scoped codomain at successor depth. [Scope deduction](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/DomainScope.v) · [Tagged constructors](../../../../../../theories/self_consistency/manuscript_step2/probe_entry/depth/ScopeNodes.v)

With another original model `X,Q` and `ArithmeticSerializationBounds.limit U ≤ X`, `DomainScope.binary` supplies `ArithmeticSerializationSyntax.certificate X Q t`, and `DomainScope.code` supplies the unary original guard `Code[t]` in that table. The certificate binds the actual binary encoding and its length and proves the original `Binary[t;b;d]` row. The final four arguments are `X Q final funded`. No receiving six model is needed for these three deductions. [Original serialization](../../../../../../theories/self_consistency/ArithmeticScopeSerialization.v) · [Certificate fields](../../../../../../theories/self_consistency/ArithmeticSerializationSyntax.v)

## Reproduction

From the repository root with the pinned toolchain, run the following in a fresh directory.

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/probe-entry/depth/replay.py /private/tmp/pts-rk-probe-depth-fresh
```

Both registered Dune endpoints passed. The fresh macOS build with Dune caching disabled compiled 289 project sources and the separate audit module. All twelve marked declarations printed closed. Recursive `rocq check -o` checked 489 libraries and reproduced the pristine 150-library context byte for byte. The archive includes the sources, exact printed signatures, commands, exit codes, source and object hashes, and both kernel logs. [Receipt](receipt.json) · [Source and kernel evidence](kernel-evidence.tar.gz) · [Context comparison](context.txt)
