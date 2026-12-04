# Bounded syntax, lookup and denotation leaves — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All changes remain local
and uncommitted; no commit/push was requested in this turn. The preceding
uncommitted proof/doc work and user logs/ and .lia.cache are preserved.

BoundedSyntax certifies original annotated constructor shapes, extensions,
scope successor and uniform valuation lookup. BoundedDenotationLeaves
assembles actual sort/variable branches and proves agreement with original
denotation, including equality closure and wrong-constructor exclusion.
The full denotation operator and material BZC reduction remain OPEN.

## Toolchain and baseline

Commands run from the repository root with the installed pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-syntax-baseline.log 2>&1
```

Exit 0, cached, empty baseline.log. This is not fresh assumption evidence.
Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1, opam 2.6.1. versions.log retains the complete package inventory.

## Incremental compiler runs

NN below denotes 01 through 07 for syntax and 01 through 03 for leaves:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedSyntax.vo > /tmp/pts-rk-bounded-syntax-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedSyntax.vo theories/ZFC_model/BoundedDenotationLeaves.vo > /tmp/pts-rk-bounded-leaves-NN.log 2>&1
```

Raw outputs are syntax-NN.log and leaves-NN.log. No command timed out.

| Attempt | Exit | Result or first error |
| --- | --- | --- |
| Syntax 01 | 1 | Formula environment needs explicit Ens argument annotations |
| Syntax 02 | 1 | Sort term code requires explicit scope in change |
| Syntax 03 | 1 | Generic formula lemma needs explicit environment for differing child scopes |
| Syntax 04 | 0 | Constructor, extension and scope certificates; eight closed reports |
| Syntax 05 | 1 | Vendored empty-set contradiction returns F, not Rocq False; destruct it |
| Syntax 06 | 0 | Uniform valuation lookup; eleven closed reports; slow formula conversion |
| Syntax 07 | 0 | Explicit iteration-value environment proof removes slow conversion; eleven reports |
| Leaves 01 | 1 | Extra closing bracket in sort-certificate destructuring; updated syntax module passes |
| Leaves 02 | 1 | Variable is a reserved keyword, not a valid section name |
| Leaves 03 | 0 | Complete sort/variable formula correctness and original-denotation agreement; six reports |

The two new tag-inversion lemmas in BoundedSyntax are compiled during leaves
01 and subsequently checked in the fresh build. They prove exclusion of all
wrong constructors, not only agreement on preselected valid examples.

The slow conversion in syntax 06 was investigated by a separate timed
compiler. mktemp -d /tmp/pts-rk-syntax-profile.XXXXXX allocated
/tmp/pts-rk-syntax-profile.BmdgDY, followed by:

```sh
opam exec --switch=pts-rk-ci -- timeout 45 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-syntax-profile.BmdgDY/BoundedSyntax.vo theories/ZFC_model/BoundedSyntax.v > /tmp/pts-rk-bounded-syntax-profile.log 2>&1
```

Exit 0. profile.log shows 16.854 seconds elaborating the direct iteration
lemma application and 15.643 seconds checking its enclosing Qed. Both the
normal build and profile completed successfully. After read-only process
inspection an attempted kill -TERM 8694 returned exit 1, "No such process":
the profile had already exited; no compiler was interrupted. Syntax 07
instead explicitly rewrites iteration_value_formula_correct on both sides
of the environment comparison. No checking flags or theorem premises change.

## Fresh model build and public type/assumption audit

mktemp -d /tmp/pts-rk-syntax-fresh.XXXXXX allocated
/tmp/pts-rk-syntax-fresh.IHhEL8. Commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-syntax-fresh.IHhEL8 --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-syntax-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/vendor/zfc ZFC -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/theories PTSrk -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-syntax-fresh.IHhEL8/AUDIT.vo docs/direct-r-handoff/verification/bzc-syntax-leaves-2026-10-14/AUDIT.v > /tmp/pts-rk-syntax-types.log 2>&1
```

Both exit 0. fresh.log contains 570 closed source-level reports, including
11 + 6 in the new modules. types.log contains full types and 18 closed
transitive Print Assumptions reports: the 17 new public endpoints and the
original ambient soundness theorem. Native numerical side conditions have
not replaced original typing or semantic values. No admission, new axiom,
unsafe cast or disabled guard/universe/positivity check was introduced.

Constructor/lookup theorems retain the hierarchy and entry bounds actually
used. The sort leaf needs none of those model parameters; the variable leaf
uses the supplied hierarchy and valuation bounds, but neither branch assumes
Choice, GCH or original soundness. The statement is agreement with original
denotes for the actual leaf terms, not the full material BZC interpretation.

## Recursive kernel checks and unchanged-core comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/vendor/zfc ZFC -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/theories PTSrk -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedSyntax PTSrkModel.BoundedDenotationLeaves PTSrkModel.ModelSoundness > /tmp/pts-rk-syntax-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-syntax-fresh.IHhEL8/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-syntax-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log have the identical upstream
context-level functional_extensionality_dep dependency, no type-in-type,
unsafe fixpoints or assumed positivity. This library-context report is
distinct from the closed public theorem reports; both are retained.

## Full local CI and source integrity

```sh
export DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-syntax-leaves-2026-10-14"
bash tools/check-local-ci.sh > /tmp/pts-rk-syntax-ci.log 2>&1
```

Exit 0. Actionlint and all 179 stages pass, including pristine upstream,
06zzbx-bounded-syntax and 06zzby-bounded-denotation-leaves. No prior stage
was removed. ci.log, stages.tsv, ci-result.txt and versions.log retain the
results; individual stage logs remain in DIRECT_R_LOG_DIR. This verifies
the host build, not a hosted GitHub Actions run or the open BZC reduction.

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/ci-check-direct-r.sh tools/check-local-ci.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
awk '/[[:blank:]]$/ {print FILENAME ":" FNR; bad=1} END {exit bad}' theories/ZFC_model/BoundedSyntax.v theories/ZFC_model/BoundedDenotationLeaves.v docs/direct-r-handoff/verification/bzc-syntax-leaves-2026-10-14/AUDIT.v docs/direct-r-handoff/verification/bzc-syntax-leaves-2026-10-14/COMMANDS.md
```

All pass. The separate whitespace check includes new files while untracked.
Unfiltered diff --check still flags raw historical compiler-log whitespace;
those records are not reformatted. Original model definitions are unchanged.
No generated object/cache or unrelated user log was staged or committed.

Exact next baseline is the first targeted audit command above. Next proof
obligation: bound and certify original scoped typing/derivation guards,
especially typ in graph_lambda and graph_application, then compose the
remaining binder/application branches and prove complete least-closure
agreement. Material cardinal/GCH/hierarchy bridges and internal soundness
translation remain afterward; neither an assumed typing table nor native
Ens soundness discharges these obligations.
