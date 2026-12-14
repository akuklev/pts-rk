# Degree bounds on the marked pass wires

`ManuscriptDegreeDescent.PeakZero.from_typing` derives the existing `StoppedHead.stopped X H s` in object EA. It takes a cap row for the two physical pass inputs, an original raw model, the cap and typing models over that raw model, and any seven-field typing row with subject `s`. The peak must be zero. The head bound, classifier, grade and telescopes are arbitrary.

| Cap instruction | Full subject | Labels | Conditions for head bound `x` and peak bound `k` |
| --- | --- | --- | --- |
| Sort | Sort of a code | Sort zero | None |
| Variable | Variable of an index code | Same variable | None |
| Product | Physical product | Sort zero | The pass freezes this constructor |
| Lambda | Lambda with its original domain and body | Lambda with the two written grades and body labels | Decode both grades by original `Natural` rows. The original `Maximum` of the first value's successor and the second value must be at most `x`. The body needs peak bound `k` |
| Application | Application of operator and operand | Application of their labels | The operator requires head and peak bounds `k,k`. The operand requires peak bound `k` |

The product clause accepts the physical product consumed by the frozen pass. The six-rule typing row supplies its manuscript typing. The free head bound on the operand and the lambda body lets a latent lambda retain a grade higher than the surrounding peak. These clauses follow `DegreePass.head` and `DegreePass.peak` on the wire constructors of `PassMachine.full` and `PassMachine.labels`. [Cap program](DegreeCaps.v) · [Native degree](../../weak_head/DegreePass.v) · [Wire layout](../../weak_head/PassMachine.v)

`DegreeCaps.build` constructs the finite least table. `DegreeCaps.install` and `DegreeCaps.inspect` operate on its guarded `Tree [subject; labels; head_bound; peak_bound]` rows. `CapPrices.funded` also pays the whole address from the fixed `Workspace.price` of a register bound. [Introduction and inversion](DegreeCaps.v) · [Constructor budget](CapPrices.v)

## Zero endpoint

A bounded EA induction follows the strict physical operator subterm. At head and peak bounds zero it installs the appropriate `Positive` row in the actual six-rule table. The marked-lambda case contradicts the strictly positive maximum. At arbitrary head bound and peak zero, an application has a neutral operator and every other head directly satisfies the literal bounded formula in `StoppedHead`. The address of the seven-field typing row pays for `Positive [s]`. The resulting bound covers every operator on that spine. The closed deduction is `PeakZero.universal`. [Address and constructor proofs](NeutralRows.v) · [Induction and endpoint](PeakZero.v)

## Successor degree

`KeptApplication.descend` takes the actual processed `Children` row at degree `Succ k`, with flag zero and outputs `x,y`. Given cap rows for the operator at `(Succ k,k)` and operand at `(q,k)`, it installs the output cap at `(z,k)`. Both `q` and `z` are arbitrary. Its only extra space premise pays the literal output address `invoke Tree [x;y;z;k]`. The pass and cap tables use the same original raw service. [Closed deduction](KeptApplication.v)

For a marked lambda, the actual kept instruction excludes rank `Succ k`. With the old upper bound this gives rank at most `k`. Malformed mark instructions contradict the cap row's literal label constructors. The more general `Rehead.after_stay` lowers the operator head bound by one while retaining **any** old peak bound, in the same cap table. Its new address is bounded by the existing guarded address. [Rank comparison](StayedLambda.v) · [In-place cap reconstruction](Rehead.v)

The positive-flag branch still requires preservation of a peak bound through the two original substitutions, including variable lookup and shifts under binders. Its typed side must supply the operand's head bound and the grade of a newly exposed result lambda. A full pass proof must combine these with the child induction, carry the paired typing certificate, and iterate through the funded degrees. The zero endpoint consumes the resulting cap on the output wires.

## Verification

The registered targets are `theories/self_consistency/manuscript_step2/arithmetic_pass/descent/PeakZero.vo`, `CapPrices.vo` and `KeptApplication.vo` in library `ManuscriptDegreeDescent`. The replay builds a fresh source snapshot, checks marked declarations and runs recursive kernel checks against the original rank context.

```sh
python3 theories/self_consistency/manuscript_step2/arithmetic_pass/descent/verification/replay.py /private/tmp/pts-degree-descent-fresh
```

The November 30 fresh run rebuilt 1,747 project modules and the assumption probe. All 14 marked reports were closed. Recursive Rocq checking accepted 1,947 libraries and returned the same assumption context as the 150-library pristine run. The receiving builds accepted both closed endpoints. [Receipt](verification/receipt.json) · [Frozen sources and raw logs](verification/acceptance.tar.gz)
