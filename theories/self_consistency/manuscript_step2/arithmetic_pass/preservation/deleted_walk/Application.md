# Dependent application in typed deletion

`ManuscriptDeletionWalk.ApplicationRule.deduct C` takes `ApplicationRule.funding C` and supplies the `TypingProgram.elim_app` argument of `Walk.run C`. The client in the verification archive checks this partial application directly. The operand and operator may both have conversion or application as their last rule.

`ApplicationRule.apply_at` uses the ordinary deletion request and credit, fixed services, old six model, both physical typing judgments, original application premises, the two bounded child induction hypotheses, and the bound on the 16 local registers. Its additional premise is the numerical formula `ApplicationPremises.price`.

The proof computes deletion on the operator's product classifier. Opening that one substitution gives the domain cut, the raised operand and the codomain cut at successor cutoff. The original dependent application substitution and the two orders of substitution give the actual cutoff-zero result row on the processed argument. The child hypotheses supply the two new proof numbers. The proof writes their literal eight-field `CApplication` parent and uses that same new number in the receiving six, label and structural rewrite rows. The trace uses the current operand certificate as its key.

## Numerical premises

Write `it h v` for `ArithmeticTermTowerBounds.iterate h v`. The local base `b` is the sum of the old depth, old product classifier code, old argument code and active replacement code. The required inequalities are `it 76 b ≤ p20`, `it 153 p20 ≤ p12` and `p14 ≤ p16`. Registers 12, 14 and 16 are the raw, six and label widths. Register 20 bounds raw payloads in the rewrite.

`ApplicationWindow.sufficient` pays these inequalities when each of the four inputs is at most `it 1008 v`, with payload width `it 1088 v`, raw width at least `it 1280 v`, six width at most `it 1536 v` and label width at least `it 1792 v`. If the old six width is at most `it 1008 v`, `earlier_inputs` reads the first three bounds from the physical operator and argument judgments.

`ApplicationOperand.from_pass` starts the full and label operand bounds from the two actual outputs of a pass at store width `Resources.store w` with `w ≤ v`. At cutoff `k` the bound is `u ≤ CertificatePrice.allowance (it 1004 v) k`. Each real `Shift[0;u;u']` preserves it at successor cutoff by `enter`. With `k ≤ it 1004 v`, `charged` gives the required `it 1008 v` bound.

## Remaining integration

The generic deletion request still quantifies over the active operand at each child. Specializing the induction to a positive physical hit requires carrying the initial operand bound through the retained binders. If a processed source six table exceeds the earlier-width guard, the caller also needs the three small syntax/depth fields from its construction. The general binder service and the other rule handlers remain arguments of the combined walk. Neither manuscript high-degree endpoint follows from this constructor alone.

## Incremental check

The local pinned compiler was Rocq 9.2 with OCaml 4.14.2. The ten implementation modules and a separate composition client compiled sequentially. Sixteen implementation assumption probes and one client probe were closed. Candidate/pristine acceptance is pending. [Receipt](verification/application.json) and [commands, client and logs](verification/application-logs.tar.gz).

For local replay with the development caches, run the following from the repository root.

```sh
work=_build/arith-marked-pass/typed/deletion-walk-incremental
for unit in ApplicationRule ApplicationWindow ApplicationOperand
do
  python3 "$work/app-check.py" "$unit" || exit 1
done
python3 "$work/check-application-client.py" _build/arith-marked-pass/typed/registered-compound/installed
```

The registered Dune target for the funded endpoint is `theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/deleted_walk/ApplicationOperand.vo`. Use `DIRECT_R_JOBS=1 bash tools/check-rocq-dev.sh` with that target for incremental development.
