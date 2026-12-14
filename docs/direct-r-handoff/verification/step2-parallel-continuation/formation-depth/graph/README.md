# Measured formation for the newest-variable application

`ManuscriptFormationGraph.Newest.from_original` takes the physical rule-6 tree for `D ⊢ t u : y` with operator classifier `Π (U b). #0`. The operand, universe index and both child derivations are arbitrary. It requires the original checker, a depth model with `iterate 256 W ≤ V`, and the ordinary subject-tag model at `Storage.ceiling W`.

The callback gets the actual two child digits `p,q`, the equation `codes[p;q] = cs`, and `y = u` from the checked substitution. The same second digit `q` proves `D ⊢ y : U b`, has `Depth.tree V H q q`, satisfies `Succ q ≤ c` for the physical application proof `c`, and carries `TagPackets.packet W K q`. The proof reuses the operand certificate, including its conversion steps and both subject-tag outputs.

`Newest.at_height` takes an existing row `Depth.tree V H c h` and returns `DepthView.below V H q h`, which witnesses a stored child height `k` satisfying `Succ k ≤ h`. This form needs only the three model premises and the original and depth rows. `Newest.formation` packages the diagonal witness as the bounded object-EA formula `MeasuredRow.pack W R V H (tj d D y (U b)) c`. Arbitrary nonsort codomains still require a general measured substitution.

[Exact checked statements](statements.txt) · [Assumption probe](FocusReceipt.v) · [Incremental results and hashes](result.json) · [Compiler logs and commands](incremental-logs.tar.gz)

Pinned Rocq 9.2 compiled the recovered units, application inversion, endpoint and probe against the local dependency cache. The four probe reports were closed under the global context. The registered incremental Dune target encountered an active shared build lock. Verification stopped with the isolated compile. This receipt covers incremental checking only.
