# Bounded original weakening — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding user changes,
logs/ and .lia.cache are preserved. No commit/push was requested in this turn;
all proof and documentation work remains local and uncommitted.

BoundedWeakening defines index and annotated-term weakening by positive
bounded least closures, not by collecting a native reference operation.
The public bounded formula certifies both relations inside Power H and
agrees with original rename/shift/Context.wr for every term and cutoff,
including arbitrary set-valued outputs. Both candidate-existence separation
instances have material BZC derivations. This does NOT finish the original
typing guards, complete denotation operator, or whole-model BZC reduction.

Verified source SHA-256 (shasum -a 256 theories/ZFC_model/BoundedWeakening.v):
2e3b70866134953e28919cbfd5a5805226c6e39aaad98159150c3b286ababb64.

## Environment and baseline

Commands run from the repository root with the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-weakening-baseline.log 2>&1
```

Baseline exit 0, cached, empty baseline.log: not fresh assumption evidence.
Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1, opam 2.6.1. versions.log retains the complete package inventory.
No toolchain was installed or changed.

## Incremental builds and diagnostics

For NN = 01 through 20, the exact build command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedWeakening.vo > /tmp/pts-rk-bounded-weakening-NN.log 2>&1
```

Raw outputs are attempt-NN.log. Results:

| Attempts | Exit | First error or result |
| --- | --- | --- |
| 01 | 1 | Dependent reduction of m+n in bump_wr |
| 02 | 1 | Empty-formula rewrite before reducing the enclosing conjunction |
| 03 | 1 | Conjunction association in index-case semantics |
| 04--07 | 1 | Incomplete automatic proof; replaced by explicit case transport |
| 08 | 1 | Extra closing parenthesis in index_rule |
| 09 | 1 | Extra closing bracket in root-rule destructuring |
| 10 | 1 | Common completeness prefix had only been applied to one induction case |
| 11 | 0 | Index least-closure agreement and structural certificates; eight reports |
| 12 | 1 | Missing bool annotation on cutoff formula parameter |
| 13 | 0 | Annotated term operator; eight reports; slow environment conversion |
| 14 | 1 | Missing bool annotation on binary-step helper parameter |
| 15 | 1 | Binder flag needed explicit instantiation in soundness helper |
| 16 | 1 | Index soundness application needed inference of the relation's H |
| 17 | 0 | All-term agreement; eight reports; deprecated tactic-hint syntax |
| 18 | 0 | Bounded least-set certificates; eight reports; hints cleaned up |
| 19 | 130 | Explicitly terminated during expensive setoid traversal |
| 20 | 0 | Final bounded formula and agreement; 20 closed reports |

mktemp -d /tmp/pts-rk-weakening-profile.XXXXXX allocated
/tmp/pts-rk-weakening-profile.wk3zXO. Two diagnostic commands, with NN = 01, 02:

```sh
opam exec --switch=pts-rk-ci -- timeout 60 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-weakening-profile.wk3zXO/BoundedWeakening.vo theories/ZFC_model/BoundedWeakening.v > /tmp/pts-rk-bounded-weakening-profile-NN.log 2>&1
```

Profile 01 timed out (124) at direct environment conversion in term_step_correct.
The corresponding ordinary build 13 passed. Explicit finite-environment
agreement removes that expensive conversion. Profile 02 located expensive
setoid traversal in weakening_formula_graph. After read-only process
inspection, kill -TERM 18745 18851 explicitly stopped build 19's timeout
process and profile 02's compiler (kill exit 0; build exit 130, profile exit
143). Neither is a successful verification or a logical counterexample.
Direct applications to each certificate replace that traversal. No theorem
premise or checking flag was changed. Both raw profiles are retained.

## Fresh build and public theorem types

mktemp -d /tmp/pts-rk-weakening-fresh.XXXXXX allocated
/tmp/pts-rk-weakening-fresh.czYBxo. Commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-weakening-fresh.czYBxo --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-weakening-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/vendor/zfc ZFC -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/theories PTSrk -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-weakening-fresh.czYBxo/AUDIT.vo docs/direct-r-handoff/verification/bzc-weakening-2026-10-14/AUDIT.v > /tmp/pts-rk-weakening-types.log 2>&1
```

Both exit 0. fresh.log contains 590 closed source-level reports, including
20 from BoundedWeakening. types.log contains full public theorem types and
21 closed transitive reports: the 20 new endpoints plus original model
soundness. Soundness of the new syntax closures needs no hierarchy premise;
completeness uses only the explicit supplied hierarchy bounds. No Choice,
GCH, original typing soundness, or an operation-agreement premise is assumed.
No admission, new axiom, unsafe cast or disabled kernel check was introduced.

## Recursive kernel checks and upstream comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/vendor/zfc ZFC -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/theories PTSrk -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedWeakening PTSrkModel.ModelSoundness > /tmp/pts-rk-weakening-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-weakening-fresh.czYBxo/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-weakening-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log have the same context-level
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep dependency
from unchanged upstream. There are no unsafe fixpoints, type-in-type
dependencies or assumed positivity. This context inventory is distinct from
the closed per-theorem assumption reports. No new context axiom was added.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-weakening-2026-10-14" bash tools/check-local-ci.sh > /tmp/pts-rk-weakening-ci.log 2>&1
```

Exit 0. Actionlint and all 180 stages pass, including pristine upstream at
723cf2ec61c737ae82ba33d2e7db44f650122b0e and new stage
06zzbz-bounded-weakening. No existing stage was removed or weakened. The
current-worktree stages may reuse cached objects; the separate fresh audit
above provides fresh assumption output. This is not a hosted CI result.
ci.log, stages.tsv, ci-result.txt and versions.log preserve the combined
driver output, individual stage results, exit status and environment.

## Source integrity and remaining obligation

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/ci-check-direct-r.sh tools/check-local-ci.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
awk '/[[:blank:]]$/ {print FNR ":" $0; bad=1} END {exit bad}' theories/ZFC_model/BoundedWeakening.v
```

All pass. The new untracked source is checked separately because git diff
does not include untracked files. Historical raw compiler logs retain their
original whitespace; an unfiltered diff check is not claimed.

Next prove a bounded least-closure certificate agreeing with ORIGINAL
Context.index at every scoped context/index, using this shift certificate.
Then encode original substitution, beta-conversion and scoped typing guards;
assemble the complete denotation operator and prove least-closure agreement.
Material cardinal/GCH/hierarchy bridges and internal soundness translation
remain afterward. Neither the native agreement proofs nor closed reports
alone establish the complete BZC + GCH + V_(omega+omega) interpretation.
