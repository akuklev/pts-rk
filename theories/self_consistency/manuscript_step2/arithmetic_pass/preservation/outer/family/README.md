# Dependent family conversion for a retained application

The scheduled input contains a typed operator whose classifier is a product with codomain `B`, the caller's original cut `Substitute[0; oldU; B; Y]`, and the forward operand equation from `oldU` to the processed operand `U`. The operand equation includes both full-term erasures. The operator can end in any six-rule constructor, including conversion. [Public interface](Family.v)

`Family.from_operator` produces one common raw/six model pair, the new full cut `Substitute[0; U; B; T]`, and witnesses `l, r, ep` for `Code[n; T; l]`, `Code[n; Y; r]` and `Tree[n; ep; l; r]`. For `Q(h) = 2^(2^h)` and positive `pool`, the caller supplies bounds of `Q(Payment.inputs pool)` on `oldU, U, B` and `Q(pool)` on the forward operand key. Each of `T, Y, ep` is bounded by `Q(Payment.written pool)`. The callback receives the actual cut, all three rows and each of the three bounds. [Callback](Family.v)

`Prepare.from_operator` recovers the codomain erasure from the operator classifier, obtains the two required scopes, and executes the new full substitution. The comparison reuses `Cuts.into` on both cuts and `Common.erased` on the same erased family. It reverses the forward operand equation and lifts it under the family once. [New cut](Prepare.v) · [Comparison](Comparison.v)

`Family.at_receiver` accepts a designated raw and six model with both widths at least `Stage.width V W pool`, where `V, W` are the source six and raw widths. It writes the new cut and all three six rows to those tables. The privately allocated variant uses that same width for both models. [Receiver construction](Stage.v) · [Output witnesses](Output.v)

The focused check compiled seven units directly with pinned Rocq 9.2 against registered dependency objects. All six marked assumption reports closed. The archive contains the per-unit command lines, exit codes, source and object hashes, and compiler logs. [Receipt](verification/receipt.json) · [Commands and logs](verification/direct-checks.tar.gz)
