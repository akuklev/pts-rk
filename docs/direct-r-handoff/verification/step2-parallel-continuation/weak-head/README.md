# Scoped six-rule evaluation and Bottom separation

The library `ManuscriptWeakHead` constructs an active reduction path for every native six-rule derivation, replays it at the original displayed classifier and grade, and excludes a closed derivation of the tagged Bottom at grade one. It also supplies a closed first-order EA deduction for the grade argument along a coded left spine.

| Declaration | Checked conclusion |
| --- | --- |
| `ScopedEvaluation.judgment` | Six auxiliary rules on intrinsically scoped de Bruijn terms. A declaration is scoped at the preceding telescope. Product fields need only syntax. Conversion takes a checked raw equality of the two tagged erasures. |
| `TaggedSyntax.product_fields` | A checked equation of Church-encoded products gives equality of both rank tags, a checked domain equation, and a checked codomain equation in the extended scope. |
| `ScopedEvaluation.substitute_judgment`, `change_context`, `preserve` | Simultaneous typed substitution, same-grade context change, and one active beta step return native six-rule derivations. The argument-child case converts the dependent result classifier back using the erased step under its family. |
| `HereditaryEvaluation.normalize` | Returns an endpoint, a finite path on the fully annotated subject, and a proof that no active redex remains. Lambda annotations and both product fields are substituted during contraction. Active reduction traverses the two application children and lambda bodies. |
| `OriginalEndpoint.weak_head_reduct` | Forgetting the two product labels gives a path of original PTS beta reductions to a term where the existing `RkEval.head_step` returns `None`. The endpoint retains its six-rule judgment. |
| `ScopedEvaluation.terminal`, `HereditaryEvaluation.closed_bottom_empty` | A head-stuck subject cannot have a variable classifier at grade zero in a context of grade-zero sort declarations. Applying a putative closed Bottom inhabitant to the fresh type variable yields precisely that judgment. `forget bottom` is definitionally `NativeProofCodes.Bottom`. |
| `SpineGradesEA.universal` | EA proves that a supplied bounded grade-and-flag history starting at zero ends at zero and every edge flag is zero. The history length, digit width and both tables are object variables. `application_edge` obtains its positive callee grade from the original checker’s `Maximum [Succ a; b; r]` fact. |
| `SpineProjection.projected_history` | Computes both tables from an actual native six-rule tree, proves the literal EA history formula in the standard interpretation and identifies its first and last digits. Conversion follows its child, application follows its operator, and the other four rules end the spine. |

The erasure uses original `Term nat n`. Sort, product and dummy markers have indices 1, 0 and 2 respectively. Rank constants use `i + 3`. Every equation carries the original `EqualityCode n` and its checker and endpoint proofs. `observed_constants` passes these three proofs and the actual code to `PTSrk.FiniteObservations.CheckedEquality.constant_separation`. Product projections 1 and 2 use this result. Projections 3 and 4 return raw equality codes. For the terminal sort-to-variable case, a closing substitution replaces every free variable with the next sort tuple. Projection 1 would then identify the two successive rank indices. The evaluator requires only constant-to-constant discrimination from the observation library.

## Manuscript status

The Zermelo revision used here has SHA-256 `0c3a1cd7671abf61e980426e9174344946691d2c260c9c74bdcb1bacb68435c8`. The relevant labels are `lem:structural-templates`, `lem:aux-one-step`, `lem:active-passes`, `lem:aux-terminal` and `thm:bs-proved`.

The native normalization proof uses hereditary substitution. At a newly exposed abstraction, inversion identifies its actual product labels. A recursive substitution into its normal body then has binder grade strictly below the incoming callee grade. This proves qualitative termination for arbitrary grades and unchecked inactive fields.

For Lemma 10.19 inside EA, the remaining construction takes a *coded* six-rule derivation and a weak-head observation and produces the spine tables with their first-grade and leaf witnesses, or a positive lambda-grade clash. At an empty inert spine it must also produce the composed classifier equation and its checked closing substitution and projection, then use internal constant discrimination. The native table extraction and the object-EA spine induction establish the two interfaces for that construction.

The subsequent native pass proof establishes the degree invariant and an elementary bound at the actual initial redex rank, with a counted path on the original terms. For Theorem 10.20, EA still needs the bounded source lift and a tower-funded history producer that retains accepted typing and erased equations. This includes the fixed-polynomial written size and work of active-step transport. The existing cut adapter consumes the resulting object-EA witnessed-soundness deduction. [Ranked pass and original-term bound](rank-pass/README.md) · [Cut adapter](../../step2-terminal-row-2026-11-28/manuscript-review/CutObstruction.v)

## Replay

From the repository root, populate the receiving dependency cache with the development build, then give the acceptance script a new output directory.

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/rocq-dev-step2-receiving" bash tools/check-rocq-dev.sh \
  theories/self_consistency/manuscript_step2/weak_head/OriginalEndpoint.vo \
  theories/self_consistency/manuscript_step2/weak_head/SpineProjection.vo
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/weak-head/replay.py \
  _build/weak-head-fresh-replay
```

The script compiles the seven owned modules and the two observation dependencies in a fresh directory, prints named theorem types and assumptions, and runs recursive `rocq check -o` on both roots. It separately exports and builds upstream `PTSrk.Ranks` at `723cf2ec61c737ae82ba33d2e7db44f650122b0e` and checks its kernel context. The receipt binds source hashes, object hashes, tool versions, commands, exits and log hashes. The logs archive includes the two kernel runs and the named theorem report. [Receipt](receipt.json) · [Logs](logs.tar.gz)
