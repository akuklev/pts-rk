# Rank-decreasing active passes on six-rule judgments

For any `D : ScopedEvaluation.judgment G s T g`, let `R = RankedNormalization.active_rank D` and `N = Bounds.nodes (OriginalEndpoint.forget s)`. The native pass normalizes the active positions in at most R passes. Every intermediate original subject has at most `tower R N` nodes. The number of original beta contractions is at most `tower R (2*N+1)`. The executable pass loop's work plus the final original node count is at most `tower R (32*N)`. Here `tower 0 x = x` and `tower (S h) x = 2^(tower h x)`.

## Binding the result

```coq
From ManuscriptWeakHead Require Import RankedNormalization.
Check @normalize_judgment.
Check @normalize_at.
Check @original_elementary.
```

Apply `normalize_judgment D` to the six-rule tree returned by source elaboration. The record provides the endpoint typing at the original classifier and grade, active normality, the counted and size-bounded trace, both numerical bounds, and agreement with the executable engine. For a supplied rank bound use `normalize_at D r cap`, where `cap : active_rank D <= r`.

`original_elementary D r cap` gives a trace on original `Term nat n` whose edges are `Reduction.step`, a proof that `DirectREval.RkEval.head_step` returns `None` at the endpoint, and the project's `Bounds.elementaryBound r 32` applied to the original input encoding size. Specialize with `r := active_rank D` and `Nat.le_refl _` for the exact starting rank. The trace follows active beta positions including argument positions and lambda bodies. [Public declarations](../../../../../../theories/self_consistency/manuscript_step2/weak_head/RankedNormalization.v)

## Descent and costs

`ActiveLabels.select` follows the supplied six-rule tree through conversions and records the binder and body-result grade of every active lambda introduction. Its substitution keeps these pairs on all copied occurrences, including lambdas that may later become callees. Products and lambda annotations retain their complete tagged expressions. The starting rank counts only actual redexes in active positions. A latent lambda by itself contributes zero.

`DegreePass.pass_descends` lowers the upper bound from `S k` to `k`. At a contraction the argument has binder grade strictly below the contracting degree. A lambda exposed by the operator child has at most the contracting degree and is checked by the parent during the same pass. `RankedNormalization.ExposedCallee.same_pass` computes two degree-two contractions, followed by one degree-one contraction, ending in sort zero. [Rank descent](../../../../../../theories/self_consistency/manuscript_step2/weak_head/DegreePass.v)

`PassMachine.execute` processes a complete tagged subject tree together with its occurrence-label tree. At a contraction it calls `Runtime.substCosted` on both trees, including substitution through inactive fields of the subject. `PassMachine.run_correct` identifies both output trees. The charges are word operations and constructor visits, with the existing costed de Bruijn shifting and substitution. The inputs to the work bound are the two prepared trees and the supplied rank. Computing source elaboration, selecting labels, preparing the input trees and rank, and producing a serialized typing or equality history require separate accounting. [Executable pass](../../../../../../theories/self_consistency/manuscript_step2/weak_head/PassMachine.v)

The result proves the native degree invariant and the raw resource estimate in manuscript lemma `lem:active-passes`. To obtain its object-EA conclusion one still needs the coded pass-history producer and an EA deduction of its preservation and descent with the supplied tower witness. The fixed-polynomial size and work of producing checked one-step typing and equality certificates are separate obligations in `lem:aux-one-step`. The source-decoration strand owns the connection to an original accepted proof.

## Replay and evidence

From the repository root with the pinned switch available, use a new directory for the second command.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/rocq-dev-step2-receiving" bash tools/check-rocq-dev.sh \
  theories/self_consistency/manuscript_step2/weak_head/RankedNormalization.vo
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/weak-head/replay.py \
  _build/weak-head-degree-fresh --degree-pass
```

The Dune development build exited 0. The fresh run compiled 12 weak-head modules and two observation modules and recursively checked 361 libraries with Rocq 9.2. All 35 named assumption reports are closed. The recursive kernel context matches the independent pristine build at `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. The shared upstream global axiom is dependent functional extensionality. The receipt binds the sources, objects, commands, logs, and manuscript revision. [Receipt](receipt.json) · [Logs and audit source](logs.tar.gz) · [Replay script](../replay.py)
