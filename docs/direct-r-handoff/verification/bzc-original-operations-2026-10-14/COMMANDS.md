# Bounded original context operations and conversion — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding user changes,
logs/ and .lia.cache are preserved. No commit/push was requested in this turn;
all changes remain local and uncommitted.

Four new modules certify ORIGINAL Context.index, push/subst_at/subst,
annotated one-step beta reduction, counted forward paths, and DefEq.def_equiv.
The last formula agrees for every original term pair, not only examples.
One-step and path soundness reconstruct native intermediate terms at the same
scope, including arbitrary set-valued outputs. All auxiliary relations are
certified by bounded formulas rather than supplied as operation tables.

This does NOT complete original scoped syntax/context/typing guards, the
complete denotation rule operator, its least-closure agreement, or the material
BZC soundness/cardinal/hierarchy translation. No promotion to bare BZC + GCH
is claimed. Candidate-existence separation instances have actual BZC deductions;
the native agreement theorems are not themselves internal BZC derivations.

## Source identity

Command: shasum -a 256 on each of these four source files.

| Source in theories/ZFC_model | SHA-256 |
| --- | --- |
| BoundedContextLookup.v | fa7272780bdf3cdd648e5acad50451ff4fc1ed7f089840461480dd669acb4eb4 |
| BoundedSubstitution.v | 272926575ab8a4432cd1d523b33097f899e5077b7f1c4b3e397f7c40a029c769 |
| BoundedReduction.v | a8ab835a8462d37d4b64a43999bc23fdee06ec18220c86e87fc4cb541c851729 |
| BoundedConversion.v | 591d61c9587dec978338967cfd83d9903ef693a4a98fba4509c56e945297c79c |

## Environment and baseline

Commands from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-context-lookup-baseline.log 2>&1
```

Baseline exit 0, cached; baseline.log is empty, not fresh assumption evidence.
Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1 and opam 2.6.1. versions.log retains the full actual CI inventory.
No toolchain was installed or changed.

## Incremental builds and diagnostics

For each module and NN listed below, the exact command has this pattern:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MODULE.vo > /tmp/pts-rk-bounded-NAME-NN.log 2>&1
```

Raw outputs retain those basenames in this directory.

| MODULE / NAME | NN | Exit | First error or result |
| --- | --- | --- | --- |
| BoundedContextLookup / context-lookup | 01 | 0 | All-context/index least-closure agreement; five reports |
| BoundedContextLookup / context-lookup | 02 | 0 | Final bounded formula, all three closures certified; eight reports |
| BoundedSubstitution / substitution | 01 | 0 | Quad certificate and original variable push; three reports |
| BoundedSubstitution / substitution | 02 | 0 | Original all-term subst_at/subst agreement; eight reports |
| BoundedSubstitution / substitution | 03 | 0 | Final formula, all four auxiliary closures certified; 13 reports |
| BoundedReduction / reduction | 01 | 1 | Extra closing parenthesis in binary_case |
| BoundedReduction / reduction | 02 | 1 | Extra closing parenthesis in beta guard assertion |
| BoundedReduction / reduction | 03 | 1 | Finite-environment map application needed parentheses |
| BoundedReduction / reduction | 04 | 1 | Parenthesis fix applied to the wrong occurrence; corrected |
| BoundedReduction / reduction | 05 | 1 | Extra closing parenthesis in reduction_rule |
| BoundedReduction / reduction | 06 | 0 | Structural rule certificates and native successor helpers |
| BoundedReduction / reduction | 07 | 0 | Full native reconstruction/completeness and bounded formula; eight reports |
| BoundedConversion / conversion | 01 | 130 | Explicitly interrupted during expensive setoid traversal |
| BoundedConversion / conversion | 02 | 0 | Counted forward paths and original beta-equivalence; eight reports |

mktemp -d /tmp/pts-rk-conversion-profile.XXXXXX allocated
/tmp/pts-rk-conversion-profile.uus4sj. Diagnostic command:

```sh
opam exec --switch=pts-rk-ci -- timeout 60 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-conversion-profile.uus4sj/BoundedConversion.vo theories/ZFC_model/BoundedConversion.v > /tmp/pts-rk-bounded-conversion-profile-01.log 2>&1
```

The profile reached setoid_rewrite ET in conversion_formula_graph. After
read-only process inspection, kill -TERM 26080 26199 stopped build 01's timeout
process and this profile's compiler (kill exit 0; build exit 130; profile exit
143). These were explicit interruptions, not timeouts or successful checks.
Direct applications of the two finite-environment equivalences replace the
expensive search. No checking flag, theorem premise or calculus rule changed.
There were no timeouts in this checkpoint. Earlier checkpoints retain their
own timeout/interruption records.

## Fresh build and public types

mktemp -d /tmp/pts-rk-original-operations-fresh.XXXXXX allocated
/tmp/pts-rk-original-operations-fresh.aBOVIG. Commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-original-operations-fresh.aBOVIG --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-original-operations-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/vendor/zfc ZFC -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/theories PTSrk -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-original-operations-fresh.aBOVIG/AUDIT.vo docs/direct-r-handoff/verification/bzc-original-operations-2026-10-14/AUDIT.v > /tmp/pts-rk-original-operations-types.log 2>&1
```

Both exit 0. fresh.log has 627 closed source-level reports, including
8 + 13 + 8 + 8 from the four new modules. types.log records the full public
types and 38 closed transitive reports: the 37 new endpoints plus original
model soundness. The original-operation correctness theorems have only the
explicit supplied hierarchy bounds, not Choice, GCH, original soundness or
an operation/conversion-agreement hypothesis. Closure soundness itself needs
no hierarchy premise. No new axiom, admission or disabled check was introduced.

In particular, original_conversion_formula_correct quantifies over every
n and t,u : original Syntax.Term nat n and equates holds of its bounded
conversion_formula with original DefEq.def_equiv nat n t u. It is a proved
predicate certificate, not a new definition replacing beta-equivalence.

## Recursive kernel checks and upstream comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/vendor/zfc ZFC -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/theories PTSrk -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedContextLookup PTSrkModel.BoundedSubstitution PTSrkModel.BoundedReduction PTSrkModel.BoundedConversion PTSrkModel.ModelSoundness > /tmp/pts-rk-original-operations-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-original-operations-fresh.aBOVIG/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-original-operations-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log have the identical context-level
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep dependency
from unchanged upstream. There are no unsafe fixpoints, type-in-type
dependencies or assumed positivity. This context inventory is distinct from
the closed per-theorem reports. No new context axiom was added.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-original-operations-2026-10-14" bash tools/check-local-ci.sh > /tmp/pts-rk-original-operations-ci.log 2>&1
```

Exit 0. Actionlint and all 184 stages pass, including pristine upstream at
723cf2ec61c737ae82ba33d2e7db44f650122b0e. The four new stages are
06zzbz0-bounded-context-lookup, 06zzbz1-bounded-substitution,
06zzbz2-bounded-reduction and 06zzbz3-bounded-conversion. No stage was
removed or weakened. Current-worktree stages may reuse cached objects;
the separate fresh audit supplies fresh assumption output. No hosted CI
result is claimed. ci.log, stages.tsv, ci-result.txt and versions.log retain
the driver output, all individual stage outcomes, exit status and toolchain.

## Source integrity and next obligation

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
awk '/[[:blank:]]$/ {print FILENAME ":" FNR; bad=1} END {exit bad}' theories/ZFC_model/BoundedContextLookup.v theories/ZFC_model/BoundedSubstitution.v theories/ZFC_model/BoundedReduction.v theories/ZFC_model/BoundedConversion.v docs/direct-r-handoff/verification/bzc-original-operations-2026-10-14/AUDIT.v
```

These checks pass. The separate whitespace check covers new untracked source,
which git diff omits. Raw compiler logs retain their original whitespace;
an unfiltered diff check is not claimed. A targeted declaration/unsafe-check
scan of all four sources returns no matches (rg exit 1). Importing the pinned
upstream module named Axioms is not a new axiom declaration.

Next certify bounded scoped term/context codes, reconstructing original
Term nat n and Ctx nat n witnesses from accepted codes at numeral n. Then
certify the original RankSorts typing/derivation guards using the checked
Context.index, subst and DefEq predicates, with no replacement checker.
Assemble the actual denotation rule operator and prove least-closure agreement
on original typed valid valuations. Internal material soundness and
cardinal/GCH/hierarchy bridges remain afterward. Native graph agreement does
not supply those internal deductions. The hierarchy-free interpretation is
a separate later question, not established by these results.
