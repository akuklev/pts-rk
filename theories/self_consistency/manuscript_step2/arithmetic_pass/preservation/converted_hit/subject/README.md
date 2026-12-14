# Subject conversion at a firing application

`ManuscriptHitSubject.Subject.from_hit` writes `Edge.path D K n (ap f u) x` in the supplied destination. Its three bounded witnesses are the erasure of the original application, the erasure of the full contractum, and the signed equation between them. Each is at most `D`.

The call takes `G z W R V H Wg Pg U P D K n f u F a b v x`, followed by these deductions in order.

1. The source original model at `W,R`, its six-rule model at `V,H`, and the generated original model at `Wg,Pg`.
2. The destination original model at `U,P` and its six-rule model at `D,K`.
3. `W ≤ z`, `V ≤ z`, `Wg ≤ z`, `iterate 2112 z ≤ U`, and `iterate 2754 z ≤ D`.
4. `F = lam a b`, the generated `Substitute[0;v;b;x]` row, and forward child paths `f → F` and `u → v` at depth `n` in `V,H`.

`Subject.from_link` consumes the actual flag-one `DegreeProgram.link` with both lambda wires and projects its full-subject substitution. `Subject.from_cut` is the shorter entry point when the child model already uses the raw service that holds the cut.

`Children.inspected` opens the processed operator’s actual erasure clause. Its physical second recursive row supplies the body erasure at depth `Succ n`. `Join.from_body` uses that row and the processed operand's erasure in the fixed substitution square. `Window.application` writes the original application’s Code. The two signed child rows and the square’s raw substitution meet in `PassErasure.fire`. This construction recovers all three scopes from Code. The same erased contractum witness occurs in the resulting Code and Tree rows.

The fees are relative to a bound on the three **input widths**, including the generated cut’s service. For `z` equal to the entering digit, these sufficient levels exceed the 2,048 positions reserved for a pass. Further use in that schedule requires smaller pricing or a separately funded placement. The result prices the subject edge. The typed deletion certificate still needs its own original-application ticket.

The [verification receipt](verification/receipt.json) contains the single-job compile commands, source and object hashes, assumption reports, and scoped kernel check.
