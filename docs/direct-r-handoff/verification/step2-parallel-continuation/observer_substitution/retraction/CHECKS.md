# Same-table retraction of an original Shift

Goodall’s inverse collection can remove a binder in the incoming observer. Both the table and the numerical proof remain available for the next recursive call. `PullShift.same_table` is the interface used by `ObserverExpansion.BankBinder.under_binder`. [Retraction](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/PullShift.v) · [Integration in the bank proof](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/BankBinder.v)

For an original checker model at width W and an observer at width V reading that checker, the head case has the following premises and conclusion. The tag selects either a whole observation or an argument demand list.

```text
Shift(0,u,w)    Tree/Children(a,cell(E,xs),w,q,d)
-------------------------------------------------
                Tree/Children(a,E,u,q,d)
```

For arbitrary cutoff k, supply the finite insertion row from E to F at k. The input observation is then at F and the conclusion at E. The fourteen-quantifier EA deduction covers arbitrary open operands, binder prefixes, tokens and witnesses. It takes neither a token-formation premise nor a head-capacity premise. [Arbitrary insertion and closed deductions](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/PullInsertion.v)

The price comparison is on the actual checker numbers. For positive indices, increment increases the original binary numeral code by at least two. This covers the carry that changes an odd low digit to an even one. Every original annotated Shift thereby satisfies `input ≤ output` on term codes. Removing a cell also decreases the environment code, including beneath a common suffix. Each new observer head fits at the incoming width. Joint bounded induction on d reconstructs the lambda, application and list clauses with the same subproofs. The variable clause reads the original smaller index and retracts the corresponding lookup. [Binary numeral order](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/NumeralOrder.v) · [Term order](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/ShiftOrder.v) · [Output inversion](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/ShiftPreimage.v) · [Lookup](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/PullLookup.v)

## Substitution

`SubstitutePullPath.universal` starts with a single original substitution and an input ledger of consecutive lambda bodies and environments. The length n is an EA variable. The existing ledger bounds its environment fields by W and identifies its last source variable with a numeral of value n. At each edge the deduction extracts the next shifted operand and substituted body from the original row. At the last digit it returns both codes, proves their equality from the selected-variable substitution, and retracts any supplied observation of the terminal output with witness d to the root operand with d. It does this for both `Tree` and `Children` at the original V. The proof constructs the intermediate operands and substituted outputs from the checker rows. The ledger carries only source subterms and environments. [Path theorem](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/SubstitutePullPath.v) · [Input ledger](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/PathSyntax.v)

`ErasingBeta.contract` gives a whole forward contraction for a body b certified by `Shift(0,u,b)`. From an observation of `app(lam(A,b),v)` and the actual `Substitute(0,v,b,y)`, it returns a bounded, checked observation of y in the same environment and observer. The original shift and substitution can be read from different checker tables. The proof extracts the function’s domain and the lambda’s body observation, cancels the original shift/substitution pair and reuses its body witness. `ErasingBeta.substituted` gives the corresponding witness-preserving substitution lemma at every certified insertion and cutoff. [Forward contraction](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/ErasingBeta.v)

General forward contraction for bodies that use the argument still needs a construction combining selected argument grafts, nonselected variables, both changing children, and their bounds under arbitrary binders. The retraction and erasing results are independent of the parent’s bounded observer test. Goodall owns the full inverse construction.

## Replay

Run in the repository with a fresh destination and the pinned toolchain.

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/observer_substitution/retraction/replay.py /private/tmp/pts-observer-retraction-fresh
```

The second stage verifies the first stage’s source and object digests, builds the erasing contraction and an additional audit root, and checks the combined dependency closure. [Replay](replay.py) · [Combined receipt](result.json) · [Staged sources, commands, object hashes and raw logs](acceptance.tar.gz)

The normal Dune targets compiled on macOS, including Goodall’s consumer. Fresh Rocq 9.2.0 checks closed all 21 marked reports. The combined recursive check covered 775 libraries and reproduced the exact 150-library pristine context, including inherited dependent functional extensionality. The archive verifies 576 source/object pairs. The 18 source files from the previous compound acceptance retain their archived bytes. This was a scoped dependency audit.
