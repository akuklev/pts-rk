# Complete bounded denotation operator — 2026-10-15

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. Work began on 2026-10-14;
the verification checkpoint uses the updated session date, 2026-10-15.
All preceding user changes, intent-to-add files, logs/ and .lia.cache are
preserved. No commit/push requested; all work remains local and uncommitted.

## Statements and exact remaining boundary

BoundedDenotationGuards.v composes uniform rank bounds with the actual
selected semantic product, annotated lambda and total application formulas.
Fourteen fixed parameters are actual model data, not denotation/typing tables
or native predicates. Numeric ranks and selector witnesses are bounded
existentially inside the formulas.

BoundedDenotationRules.v defines the complete five-branch positive operator
on scope/context/valuation/annotated-term/value tuple codes. Scoped syntax and
original RankSorts typing use their full checked formulas. Recursive nodes
and universal family premises occur only positively. The branch and one-step
correctness theorems work for arbitrary candidate sets; their semantic
reference uses the original selected operations and explicit hierarchy,
classical, cardinal, choice and selector premises.

The least relation is defined using the generic positive bounded closure.
Its final judgment formula certifies that relation inside Power H. The
following endpoints are unconditional (their full types are in types.log):

```coq
relation_closed H s : BC.closed H rule (parameters H s) (relation H s)
relation_minimal H s R :
  INC R H -> BC.closed H rule (parameters H s) R -> INC (relation H s) R
judgment_formula_correct H s j :
  holds judgment_formula (judgment_env H s j) <-> IN j (relation H s)
denotation_candidate_exists_in_BZC :
  derives BZC 16 nil (bounded_separation fzero (BC.least_formula rule))
```

The last theorem is an actual material deduction of the candidate's bounded
Separation instance. These statements do NOT yet equate membership in the
least relation with original Denotation.denotes. In particular, the name
original_cases_correct concerns ONE STEP, not the full inductive denotation.
It removes scoped guards on original H-valued inputs and characterizes leaves;
its three non-leaf alternatives are the checked semantic branch predicates.
All correctness proofs are native Ens metatheorems. Internal material model
soundness/cardinal/hierarchy derivations and promotion to bare BZC + GCH
remain OPEN. No global hierarchy existence theorem is silently assumed.

## Source identity and toolchain

Command:

```sh
shasum -a 256 theories/ZFC_model/BoundedDenotationGuards.v theories/ZFC_model/BoundedDenotationRules.v
```

| Source | SHA-256 |
| --- | --- |
| BoundedDenotationGuards.v | b03319a563b415d63a69ccdd2acd99a159f3c2661dbe770d9c2ec3b7253bed8d |
| BoundedDenotationRules.v | 2b07ce4a474b1a7a7bcb689f75ee66759c191f2250ac64754d3388afab2de1e6 |

Commands run from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-denotation-rules-baseline.log 2>&1
```

Baseline exit 0, cached; baseline.log is empty, not fresh assumption evidence.
Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1 and opam 2.6.1. versions.log preserves the actual CI inventory.
No toolchain installation or modification.

## Incremental guards builds

For NN below, the exact command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotationGuards.vo > /tmp/pts-rk-denotation-guards-NN.log 2>&1
```

| NN | Exit | First error or result |
| --- | --- | --- |
| 01 | 1 | Cannot infer the Prop placeholder in change, line 120 |
| 02 | 0 | Complete formula definitions and environment wrappers |
| 03 | 1 | apply in cannot infer universally quantified x, line 211 |
| 04 | 0 | All four correctness theorems, four closed reports |

Explicit finite environments and direct implication application fix the
errors; neither theorem premises nor checking settings were weakened.

## Incremental complete-rule builds

For NN below, the exact command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotationRules.vo > /tmp/pts-rk-denotation-rules-NN.log 2>&1
```

| NN | Exit | First error or result |
| --- | --- | --- |
| 01 | 1 | Node environment unification, r versus fin_match j r, line 130 |
| 02 | 1 | Missing closing parenthesis in lambda branch, line 165 |
| 03 | 0 | Helpers and complete positive operator definitions |
| 04 | 1 | Product-guard rewrite does not match normalized up 7, line 273 |
| 05 | 1 | Same mismatch after local unfolding control, line 274 |
| 06 | 1 | Same mismatch with Show diagnostic, line 275 |
| 07 | 1 | Cannot infer the Prop placeholder in change, line 285 |
| 08 | 1 | Missing BoundedModelData import for omega_subset_envelope, line 286 |
| 09 | 1 | Same missing import; lambda/application proofs had also been added |
| 10 | 0 | All three semantic branch equivalences, three closed reports |
| 11 | 1 | Cannot infer the Prop placeholder in change, line 432 |
| 12 | 1 | Valuation certificate conjunction order reversed, line 438 |
| 13 | 130 | Explicitly terminated slow generic apply, not a timeout |
| 14 | 0 | One-step/least-closure/formula theorems, 11 closed reports |

After attempt 08, further branch proofs were added before the missing import
was corrected; attempt 09 records that same failure. The final source has no
diagnostic Show. Local Opaque in the correctness section only controls proof
unfolding; it does not disable checking or replace a definition with an axiom.

The profile used the fresh output directory allocated by
mktemp -d /tmp/pts-rk-denotation-rules-profile.XXXXXX:

```sh
opam exec --switch=pts-rk-ci -- timeout 60 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-denotation-rules-profile.WL2Fcn/BoundedDenotationRules.vo theories/ZFC_model/BoundedDenotationRules.v > /tmp/pts-rk-denotation-rules-profile-01.log 2>&1
```

Read-only process inspection identified the owned timeout/build process
41728 and diagnostic compiler 41878. kill -TERM 41728 41878 explicitly
stopped them (build exit 130, profile exit 143). No timeout occurred. The
last completed profile command is Proof after relation_closed, at character
25757. Generic apply BC.least_closed triggered expensive rule unfolding;
exact with all arguments fixes it. The same explicit style is used for
least_minimal and least_set_correct_params. No theorem or checking flag changed.

## Fresh audit

mktemp -d /tmp/pts-rk-denotation-rules-fresh.XXXXXX allocated
/tmp/pts-rk-denotation-rules-fresh.TokTtu. Command:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-denotation-rules-fresh.TokTtu --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-denotation-rules-fresh.log 2>&1
```

Exit 0, with 694 closed source-level reports, including all 15 new audited
endpoints. The explicit public-type audit uses the same fresh objects:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/vendor/zfc ZFC -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/theories PTSrk -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-denotation-rules-fresh.TokTtu/AUDIT.vo docs/direct-r-handoff/verification/bzc-denotation-rules-2026-10-15/AUDIT.v > /tmp/pts-rk-denotation-rules-types.log 2>&1
```

Exit 0. types.log contains the full public types and 16 closed transitive
reports: 15 new endpoints plus original model soundness. The operation and
one-step statements retain their explicit actual-model premises; closed
reports do not assert derivability of those premises or soundness in BZC.

## Recursive kernel checks and upstream comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/vendor/zfc ZFC -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/theories PTSrk -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedDenotationGuards PTSrkModel.BoundedDenotationRules PTSrkModel.ModelSoundness > /tmp/pts-rk-denotation-rules-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-denotation-rules-fresh.TokTtu/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-denotation-rules-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log retain only the identical
context-level Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep
dependency of unchanged upstream. There are no unsafe fixpoints, type-in-type
dependencies or assumed positivity. This context inventory differs from
the closed per-theorem reports. Full local CI separately rebuilds pristine
upstream. Usual physical/logical load-path remapping warnings are retained.
No new axiom, admission or disabled check was introduced.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-denotation-rules-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-denotation-rules-ci.log 2>&1
```

Exit 0. Actionlint and all 191 stages pass, including pristine upstream
723cf2ec61c737ae82ba33d2e7db44f650122b0e and the two new stages
06zzbz9-bounded-denotation-guards and 06zzbza-bounded-denotation-rules.
No stage was removed or weakened. Worktree stages may reuse caches; the
separate absolute-build-directory audit supplies fresh assumption output.
No hosted CI result is claimed. ci.log, ci-result.txt, stages.tsv, versions.log,
upstream-commit.txt, 01-upstream.log and the two new stage logs are retained.

## Integrity checks

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
awk '/[[:blank:]]$/ {print FILENAME ":" FNR; bad=1} END {exit bad}' theories/ZFC_model/BoundedDenotationGuards.v theories/ZFC_model/BoundedDenotationRules.v docs/direct-r-handoff/verification/bzc-denotation-rules-2026-10-15/AUDIT.v docs/direct-r-handoff/verification/bzc-denotation-rules-2026-10-15/COMMANDS.md
git diff --cached --stat
```

All exit 0 after final documentation edits; the cached diff is empty.
The explicit whitespace check covers untracked new files, which git diff
omits. Original kernel/arithmetic/normalization/vendor sources remain
unchanged. Historical raw log whitespace is retained; no user logs or
generated caches are staged.

## Next exact proof obligation

Prove sound reconstruction from the bounded least relation and completeness
for every original typed term under a valid valuation, obtaining agreement
with Denotation.denotes at the SAME value, not merely decoded membership.
Use the checked arbitrary-code scoping/typing reconstruction, positive least
closure, and the existing GraphDenotation family bounds/agreement. A native
reference predicate may be used only as a metatheoretic comparison object,
never substituted for the bounded relation or claimed as material separation.
The graph-agreement proof uses ambient soundness; it does not supply an
internal BZC proof. Material semantic validity, normalization/soundness and
cardinal/GCH/hierarchy bridges remain after this native agreement theorem.

Next baseline command in the pinned environment (may reuse caches):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
