# Bounded-closure foundation checkpoint — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. This verifies uncommitted
local proof/audit changes. No commit or push is requested for this checking
continuation. Existing user logs/ and generated .lia.cache are preserved.
There is one new proof module; original PTS, denotation, soundness, arithmetic,
normalization-complexity and vendor proof sources are unchanged.

## Environment and targeted baseline

At the repository root on macOS, using the already installed environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/Denotation.vo theories/ZFC_model/BoundedFormulaSelection.vo theories/ZFC_model/MaterialZermelo.vo > /tmp/pts-rk-bzc-check-baseline.log 2>&1
```

Exit 0, cached; baseline.log is empty. This is not fresh compiler evidence.
OCaml 4.14.2, Dune 3.23.1, Rocq core 9.2.0, Stdlib 9.1.0,
Equations 1.3.2+9.2, opam 2.6.1. The CI inventory is in versions.log.

## Incremental proof development — failures retained

After each patch, run this command, replacing NN by the attempt number
01 through 09. Each raw attempt-NN.log is retained unmodified:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedClosure.vo > /tmp/pts-rk-bounded-closure-NN.log 2>&1
```

| Attempt | Exit | First error / result |
| --- | --- | --- |
| 01 | 1 | Inductive constructor patterns require the explicit index |
| 02 | 1 | Dependent rule environment must be an argument of the match result |
| 03 | 1 | Excess parenthesis in a redundant environment assertion |
| 04 | 1 | Extensionality proof generated a different number of tactic goals |
| 05 | 1 | Comp predicate inference picked a constant instead of the intended abstraction |
| 06 | 0 | Ens closure, fixed point, and material candidate-existence instance; eight closed reports |
| 07 | 1 | Final repeat-split overexpanded the abstract theorem's result |
| 08 | 0 | Arbitrary-membership closure theorem added; nine closed reports |
| 09 | 0 | Bounded induction added; ten closed reports |

No timeout occurred. Only actual proof/type/syntax errors were repaired;
the target was not weakened and no axioms/admissions were added.

## Fresh build and explicit theorem/assumption audit

Allocate a fresh absolute directory with
`mktemp -d /tmp/pts-rk-bzc-closure-fresh.XXXXXX`, which returned
`/tmp/pts-rk-bzc-closure-fresh.2YN31I`:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-bzc-closure-fresh.2YN31I --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-bzc-closure-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/vendor/zfc ZFC -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/theories PTSrk -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-bzc-closure-fresh.2YN31I/AUDIT.vo docs/direct-r-handoff/verification/bzc-bounded-closure-2026-10-14/AUDIT.v > /tmp/pts-rk-bzc-closure-types.log 2>&1
```

Both exit 0. fresh.log has 456 closed source-level assumption reports,
including all ten in the new module. AUDIT.v prints the full new public
types and unchanged conditional original model theorem types; types.log
contains nine closed transitive assumption reports. Loadpath remapping,
existing notation and large-nat warnings remain visible, not suppressed.

The new arbitrary-membership theorem has ONLY the ordinary powerset axiom
and Separation for actual Bounded.Formula syntax as its existence premises.
There is no Ens, Replacement, Choice, GCH, hierarchy or PTS-soundness premise.
The bounded-induction theorem uses bounded Separation and the least-closure
properties established by that theorem. These are model-independent
semantic results. candidate_exists_in_BZC is additionally an actual material
deduction of its separation instance. Neither statement yet instantiates
the rules for original denotation or translates the full model proof.

## Recursive kernel checks and upstream context comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 600 rocq check -silent -o -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/vendor/zfc ZFC -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/theories PTSrk -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedClosure PTSrkModel.ModelSoundness > /tmp/pts-rk-bzc-closure-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-bzc-closure-fresh.2YN31I/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-bzc-closure-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log have the identical upstream
dependency-context axiom
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep,
with no type-in-type, unsafe (co)fixpoints or assumed positivity. This
context-level dependency is distinct from the closed theorem reports above.
No dependency-admission or unsafe-checking flags were used.

## Complete local CI and source integrity

```sh
export DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-bounded-closure-2026-10-14"
bash tools/check-local-ci.sh > /tmp/pts-rk-bzc-closure-ci.log 2>&1
git diff --exit-code HEAD -- theories/Syntax.v theories/AbstractRewriting.v theories/Congruence.v theories/Reduction.v theories/Confluence.v theories/DefEq.v theories/Context.v theories/Typing.v theories/Inversions.v theories/Preservation.v theories/SN.v theories/Ranks.v theories/dune vendor/zfc theories/Interpretation_of_R theories/NormalizationComplexity
bash -n tools/check-direct-r.sh tools/ci-check-direct-r.sh tools/check-local-ci.sh
git diff --check
```

All exit 0. actionlint and all 172 stages pass, including an isolated
pristine upstream build and the added 06zr2-bounded-closure stage. Existing
coverage and failure propagation are unchanged. ci.log, stages.tsv and
ci-result.txt retain the driver result; per-stage originals remain in the
specified local CI log directory. This is local evidence, not a claim of
a hosted GitHub Actions run.

The new model audit alias includes BoundedClosure. First remaining goal:
encode syntax/context/valuation/value judgments and the actual positive
denotation rules in a fixed set J, localize family premises to bounded set
graphs, and prove agreement on original typed valid valuations. Material
cardinal-comparison/GCH/hierarchy bridges and the internal proof translation
remain open. The entire model is NOT yet certified in material BZC.
