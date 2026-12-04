# Original selected graphs in material BZC — 2026-10-15

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All pre-existing dirty work,
intent-to-add files, user logs/ and .lia.cache preserved. No staging, commit,
push, installation or external write requested or performed.

## Exact proof boundary

MaterialValueBounds derives the ORIGINAL three-union application value bound
from the ORIGINAL ordered pair: y belongs to its singleton, which belongs to
the inner pair, which belongs to the edge, which belongs to the graph.
Three Union operations suffice; no native application theorem supplies an
internal deduction. Union also derives existence of this bound.

MaterialSelectionValue composes this bound with MaterialApplication and the
actual subset selector's laws. Application is internally equivalent to the
ORIGINAL union-valued applyValueF at an inhabited selector input. Its bounded
fiber specialization is internally equivalent to application-based selection
on inhabited fibers. The inhabited premise is necessary: union-valued
application can return the empty set on an empty fiber.

MaterialSelectedGraphs uses the LITERAL existing
BoundedFormulaSelection.selection_certificate, with the same output/input
and four parameter slots. Bounded renaming identities connect its fiber
clauses to exact fiber membership. Material proofs derive its totality and
uniqueness, then collect its actual function graph by bounded Separation over
the Cartesian product. Original BoundedBijections.graphF and
BoundedProducts.totalF/uniqueF hold, and every lookup satisfies the original
source predicate. Source uniqueness is NOT required.

The final theorem constructs the selector and three-union witnesses internally:

```coq
bounded_formula_choice k n p (f : Fin k -> Fin n) (X Y : Fin n) :
  derives BZC n nil (impl (relation_totalF p f X Y)
    (ex (chosenF p (fun i => fsucc (f i)) fzero (fsucc X) (fsucc Y)))).
```

Here p : Bounded.Formula (S (S k)) is an ARBITRARY syntactically bounded
source relation. chosenF asserts all three existing bounded function laws
and, for every original application edge, satisfaction of p. Its only
object-language premise is source totality, not a selector, bound, graph,
source uniqueness, denotation table or soundness theorem. All deductions
construct original MaterialSetTheory.derives terms. Material BZC Choice is
used; GCH, a supplied hierarchy, Replacement, native semantic agreement and
semantic completeness are not used to derive them.

This is NOT a completed material model reduction. Next instantiate with the
actual BoundedDenotationChoice.family_formula and derive the requisite
totality/validity transport INTERNALLY as part of soundness induction. Merely
specializing the generic theorem while assuming that material source-totality
sentence would not finish soundness. Existing native family choice/ambient
soundness cannot be imported back as a material justification. Internal
normalization and cardinal/comparison/GCH/hierarchy bridges remain open.
No bare-BZC + GCH promotion is claimed.

## Frozen sources and environment

| Source | Lines | SHA-256 |
| --- | --- | --- |
| MaterialValueBounds.v | 103 | d878f2361ce8856c128ea8dc68e546da20916a69c99187b6795558df510387ce |
| MaterialSelectionValue.v | 138 | 70a244ad374b06b3d2969cfc107c63807216605076e30fc5d90b9b59699acb4a |
| MaterialSelectedGraphs.v | 448 | 5da421ed38f051b002f245b4ed4726a16a693a9691f9c218972368406dfe26ca |

All commands below run from the repository root in the existing pinned switch:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- rocq -v
opam exec --switch=pts-rk-ci -- dune --version
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-selected-graphs-baseline.log 2>&1
```

Baseline exit 0, cached. Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2, Dune 3.23.1, opam 2.6.1. Complete inventory: versions.log.

## Incremental compiler evidence

Each attempt uses NN as its two-digit attempt number:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialValueBounds.vo > /tmp/pts-rk-material-value-bounds-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialSelectionValue.vo > /tmp/pts-rk-material-selection-value-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialSelectedGraphs.vo > /tmp/pts-rk-material-selected-graphs-NN.log 2>&1
```

Value bounds attempt 01 exits 0 with four closed reports. Selection value
attempt 01 exits 0 with three closed reports.

| Selected graphs attempt | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 1 | candidate_body needed the existing embedding/renaming identity |
| 02 | 1 | Redundant embedding rewrite before a matching subterm existed |
| 03 | 1 | Candidate renaming still opaque in literal certificate expansion |
| 04 | 0 | Literal certificate bridge; two closed reports |
| 05 | 1 | Redundant certificate_rename rewrite after reduction |
| 06 | 1 | change could not infer the proof-context placeholder |
| 07 | 1 | Shifted parameter maps needed an explicit certificate identity |
| 08 | 0 | Derived certificate totality/uniqueness; five closed reports |
| 09 | 1 | Repeated f_equal passed the required rename_ext goal |
| 10 | 1 | Fin transport hid the parameter-map occurrence during rewrite |
| 11 | 1 | Restricted cbn still retained the Fin transport |
| 12 | 1 | Reflexivity/rewrite alternatives did not expose that transport |
| 13 | 1 | Diagnostic goal confirms the remaining eq_rect; retained raw |
| 14 | 0 | Full reduction fixes transport; selected graph laws, nine reports |
| 15 | 0 | Final bounded_formula_choice; ten closed reports |

Every first actual compiler error was fixed before proceeding. No timeout or
interrupted compiler process. Temporary diagnostic output was removed. No
admission, new axiom, assumed target, unsafe cast, disabled check, altered PTS
rule, annotation erasure or native semantic-completeness shortcut.

## Fresh compilation and public types

mktemp -d /tmp/pts-rk-material-selected-graphs-fresh.XXXXXX allocated
/tmp/pts-rk-material-selected-graphs-fresh.YEYeFF.

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-material-selected-graphs-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/theories PTSrk -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-selected-graphs-2026-10-15/AUDIT.v > /tmp/pts-rk-material-selected-graphs-types.log 2>&1
```

Fresh model compilation exits 0 with 805 closed reports. The explicit
public-type audit exits 0 with 19 closed transitive reports. AUDIT.v prints
all 17 new public endpoint types, chosenF
and selectorF, earlier bounded selection laws, and original model soundness,
then their transitive assumptions. The latter retains explicit original
typing/well-formedness/valuation and supplied-model premises. A closed report
does not discharge them.

## Recursive kernel checks

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/theories PTSrk -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialValueBounds PTSrkModel.MaterialSelectionValue PTSrkModel.MaterialSelectedGraphs PTSrkModel.ModelSoundness > /tmp/pts-rk-material-selected-graphs-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-selected-graphs-fresh.YEYeFF/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-selected-graphs-core-kernel.log 2>&1
```

Both checks exit 0. Imported-context inventories retain only the unchanged
upstream Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep.
No unsafe fixpoints, type-in-type or assumed positivity. The independent
original core inventory is byte-identical to the preceding checkpoint; core
sources match pristine upstream. Context inventories are distinct from the
closed per-theorem Print Assumptions reports.

## Complete local CI and integrity

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-selected-graphs-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-selected-graphs-ci.log 2>&1
git diff --exit-code -- 'theories/*.v' ':!theories/*/*.v' theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
git diff --exit-code 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
git diff --cached --stat
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- AGENTS.md docs/DirectR-CI.md docs/direct-r-handoff/DECISIONS.md docs/direct-r-handoff/STATE.md theories/ZFC_model tools/ci-check-direct-r.sh
```

Local CI exit 0. Actionlint and all 205 stages pass, including pristine
upstream 723cf2ec61c737ae82ba33d2e7db44f650122b0e and the three added material
stages 06zzbzm/n/o. No stage removed or weakened; no hosted CI result claimed.
Original core matches pristine upstream exactly. Original kernel, arithmetic,
normalization and vendor sources unchanged. Cached diff empty. Shell syntax
and scoped whitespace checks pass. Raw source-integrity checks find no
admissions/new axioms/disabled checks in the new modules.

Raw logs are copied with cp -n, retaining basenames and original paths, and
not overwriting historical evidence. No unrelated user logs or generated
caches are included. Next baseline command:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
