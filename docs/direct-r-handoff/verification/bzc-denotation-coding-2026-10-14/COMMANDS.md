# Denotation-foundation checkpoint — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. Changes remain local and
uncommitted; no commit/push was requested for this checking continuation.
The preceding uncommitted BoundedClosure work, user logs/ and generated
.lia.cache are preserved. Four new proof modules implement actual graph
agreement, faithful original judgment coding, the bounded universal family
premise, and the bounded predicate for the actual dependent-function set.
The complete material BZC + injection-gap GCH + V_(omega+omega) reduction
remains OPEN. No public theorem assumes that reduction as a hypothesis.

## Toolchain and baseline

Run from the repository root with the installed pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedClosure.vo theories/ZFC_model/Denotation.vo theories/ZFC_model/BoundedFormulaSelection.vo > /tmp/pts-rk-bzc-denotation-baseline.log 2>&1
```

Exit 0, cached; baseline.log is empty. This is not fresh assumption evidence.
Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1, opam 2.6.1. See versions.log for the full package inventory.

## Incremental compiler runs

All raw logs are retained under their original basenames. NN below ranges
over the numbered attempts for each module. Every command used timeout 180,
and no timeout occurred. Each first compiler error was fixed before further
proof extension.

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/GraphDenotation.vo > /tmp/pts-rk-graph-denotation-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/GraphDenotation.vo theories/ZFC_model/DenotationCoding.vo > /tmp/pts-rk-denotation-coding-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotationFamily.vo > /tmp/pts-rk-bounded-denotation-family-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedSemanticProduct.vo > /tmp/pts-rk-bounded-semantic-product-NN.log 2>&1
```

| Module / attempts | Exit | Result or first error |
| --- | --- | --- |
| Graph 01 | 1 | Explicit code arguments required for decoding_extensional |
| Graph 02 | 0 | Six closed reports; realization added afterward and checked in coding 01 |
| Coding 01 | 1 | Fin constructor patterns require explicit indices; updated GraphDenotation compiles with seven reports |
| Coding 02 | 1 | Valuation-code induction hypothesis requires explicit environments and index |
| Coding 03 | 1 | Missing Preservation import for original wf |
| Coding 04 | 0 | Eight closed reports |
| Coding 05 | 1 | Remaining field-bound subgoals in judgment-membership certificate |
| Coding 06 | 0 | Nine closed reports, including judgment-member correctness |
| Family 01 | 1 | Missing Ens annotation on the formula environment |
| Family 02 | 1 | Couple_Prod_IN projection needs its membership proof first |
| Family 03 | 1 | Cannot infer the proposition hole in change |
| Family 04 | 0 | Four closed reports |
| Family 05 | 0 | Compiled original-family formula added; five closed reports |
| Product 01 | 1 | apply_value_formula_correct needs the explicit extended environment |
| Product 02 | 1 | decoder_value_bound does not take HW as a premise |
| Product 03 | 1 | Dependent fin_match environment must be reduced before parameter rewriting |
| Product 04 | 1 | Remaining shifted environment in the graph-bound clause |
| Product 05 | 0 | Five closed reports |
| Product 06 | 0 | Removed unnecessary GraphDenotation dependency; five closed reports |

No original PTS rule, annotation, typing relation, or original semantic
definition was changed. No admission, axiom, unsafe flag or disabled check
was introduced. Native graph agreement uses established ambient soundness
for bounds/coherence; it is explicitly not a material BZC soundness proof.

## Fresh builds, theorem types and transitive assumptions

The pre-product checkpoint used a directory allocated by
`mktemp -d /tmp/pts-rk-denotation-fresh.XXXXXX`, returning
/tmp/pts-rk-denotation-fresh.QaRxBu. Its command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-denotation-fresh.QaRxBu --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-denotation-fresh.log 2>&1
```

Exit 0, 539 closed reports (pre-product-fresh.log). The earlier AUDIT.v
omitted the two product checks/reports in the current file; compiling it
with the same rocq c command below, substituting that earlier build path
and /tmp/pts-rk-denotation-types.log, passed with 14 closed reports. Recursive
checking of BoundedDenotationFamily and ModelSoundness also passed using
that path and /tmp/pts-rk-denotation-kernel.log. Those raw outputs are
pre-product-types.log and pre-product-kernel.log.

The final fresh directory was allocated with
`mktemp -d /tmp/pts-rk-denotation-final.XXXXXX`, returning
/tmp/pts-rk-denotation-final.ZBWPSb:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-denotation-final.ZBWPSb --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-denotation-final-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/vendor/zfc ZFC -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/theories PTSrk -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-denotation-final.ZBWPSb/AUDIT.vo docs/direct-r-handoff/verification/bzc-denotation-coding-2026-10-14/AUDIT.v > /tmp/pts-rk-denotation-final-types.log 2>&1
```

Both exit 0. fresh.log contains 544 closed source-level reports, including
7/9/5/5 in the four new modules. types.log records the full checked public
theorem types and 16 closed transitive Print Assumptions reports. In
particular graph agreement and original realization retain the original
explicit model premises. The bounded function-set theorem needs only the
supplied hierarchy and its stated code/graph bounds, not Choice/GCH or
original typing soundness. No unconditional material BZC model theorem is
claimed. Loadpath remapping and other compiler warnings are retained.

## Recursive kernel and unchanged-core checks

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/vendor/zfc ZFC -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/theories PTSrk -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedDenotationFamily PTSrkModel.BoundedSemanticProduct PTSrkModel.ModelSoundness > /tmp/pts-rk-denotation-final-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-denotation-final.ZBWPSb/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-denotation-final-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log report the same upstream
dependency-context axiom:
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep.
Neither reports type-in-type, unsafe fixpoints or assumed positivity.
This context-level dependency is distinct from the closed theorem reports.
No dependency-admission or unsafe checking options were used.

## Complete local CI and source integrity

```sh
export DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-denotation-coding-2026-10-14"
bash tools/check-local-ci.sh > /tmp/pts-rk-denotation-ci.log 2>&1
export DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-denotation-final-2026-10-14"
bash tools/check-local-ci.sh > /tmp/pts-rk-denotation-final-ci.log 2>&1
```

Both exit 0: actionlint and all 175 pre-product / 176 final stages pass,
including isolated pristine upstream. No stage was removed and CI was not
weakened. pre-product-ci.log and ci.log retain driver output; the adjacent
stage tables and result files retain all results. Hosted Actions was not run.

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/ci-check-direct-r.sh tools/check-local-ci.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
```

All exit 0. Existing model proof sources are likewise unchanged; only new
proof modules, Dune/CI integration and continuity/audit documents are edited.
Unfiltered git diff --check reports trailing spaces in the retained raw
compiler logs from the preceding checkpoint. These logs are preserved
verbatim, not reformatted to hide those diagnostics. The source/document
check above is clean. New verification logs are also retained verbatim.
The new untracked source/audit files were checked separately with awk for
trailing whitespace, exit 0 and no diagnostics. A preliminary no-index
diff --check against /dev/null returned 1 without diagnostics (the files
differ); it was not treated as a compiler failure or a clean exit 0.

## Remaining theorem and next exact command

First assemble the COMPLETE positive bounded denotation rule operator:
syntactic typing/lookup tables, selected product code, lambda and application
guards, and the already certified universal family premise. Then prove
agreement of its least closure with original denotation on original typed
valid valuations. The existing native graph-agreement theorem is not that
least-closure theorem. Material cardinal/comparison/GCH and hierarchy
bridges and the internal soundness translation remain afterward.

Next baseline command, with the environment above:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
