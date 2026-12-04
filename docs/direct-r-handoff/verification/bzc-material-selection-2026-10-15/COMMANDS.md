# Internal material bounded selection — 2026-10-15

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding changes,
intent-to-add files, user logs/ and .lia.cache are preserved. No staging,
commit or push requested or performed; cached diff remains empty.

## Exact proof boundary

MaterialLogic.v derives contextual weakening, cut, equality transport and
renaming/substitution identities from the ORIGINAL MaterialSetTheory.derives
constructors. It does not extend the calculus or assume completeness.

MaterialBoundedSelection.v constructs actual derives MaterialZermelo.BZC
proofs, not Ens truth. Power Set gives Q = Power Y. Bounded Separation gives
its nonempty subsets N, and the existing Choice axiom gives an ordinary
graph selector c on N. Bounded Separation gives each fiber of an arbitrary
syntactically bounded predicate p; Extensionality proves fiber uniqueness.
The new separated set never occurs in its own defining predicate.

The unbounded exact-membership fiber predicate is proved equivalent inside
the calculus to two bounded containment conditions. The selected predicate
quantifies its fiber inside Q and uses the existing applicationF c K y.
It is syntactically bounded, not an arbitrary Prop atom. Selection totality
on inhabited fibers, value correctness and uniqueness are internal proofs.
bounded_selection_laws quantifies all output values, not finite examples.
bounded_selected_subset_exists is the actual bounded-Separation instance
for the selected output subset. Neither GCH, a supplied hierarchy, native
denotation, Ens choice nor ambient soundness is a premise of these results.

Representative unconditional theorem types (all variables universally
quantified in the Rocq declarations; exact full types are in types.log):

```coq
bounded_subset_selector_exists n (Y : Fin n) :
  derives BZC n nil (selector_existsF Y).

bounded_selection_laws n p (Y Q N c : Fin n) :
  derives BZC n nil
    (impl (powerF Q Y)
      (impl (nonempty_subsetsF N Q)
        (impl (choiceFunctionF N c) (selection_lawsF p Y Q c)))).

bounded_selected_subset_exists n p (Y Q c : Fin n) :
  derives BZC n nil (bounded_separation Y
    (bounded_selectedF (rename_formula (weak (@fsucc n)) p)
      (fsucc Y) (fsucc Q) (fsucc c) fzero)).
```

The selected output subset is NOT a collected function graph. Still to
derive internally: original non-Kuratowski ordered-pair laws, bounding and
collecting the selected graph, its application/function laws, and agreement
with the earlier union-valued applyValueF selection predicate. Do not silently
identify the new predicate with that older predicate. Native denotation-family
choice, product/lambda realization and soundness have NOT thereby become
material deductions. Internal validity transport, soundness/normalization
and cardinal/GCH/hierarchy bridges remain open. No completed reduction to
BZC + GCH + V_(omega+omega), or promotion to bare BZC + GCH, is claimed.

## Source identity and environment

```sh
shasum -a 256 theories/ZFC_model/MaterialLogic.v theories/ZFC_model/MaterialBoundedSelection.v
```

| Source | Lines | SHA-256 |
| --- | --- | --- |
| MaterialLogic.v | 170 | 11b5f16c4a9390f01826ffa230ebb4925dd61c5fb82aadd0e2e39bfe63fb428b |
| MaterialBoundedSelection.v | 547 | 2741c617893dcd6b771d33079ca4d8af45095108e72c4c5f97f7121b7ab71fbe |

Commands run from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- rocq -v
opam exec --switch=pts-rk-ci -- dune --version
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-selection-baseline.log 2>&1
```

Baseline exits 0, cached. Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2, Dune 3.23.1, opam 2.6.1. Full CI inventory is in versions.log.
No installation or toolchain configuration change.

## Incremental compiler evidence

Each attempt runs the following command with NN replaced by its two-digit
number. Raw logs preserve the actual compiler messages and warnings.

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialLogic.vo > /tmp/pts-rk-material-logic-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialBoundedSelection.vo > /tmp/pts-rk-material-selection-NN.log 2>&1
```

MaterialLogic attempts 01--03 exit 1: unfinished structural-induction case,
dependent-elimination binder name, reused context binder. Attempt 04 exits
0 with four closed reports. Later extensions compile as selection dependencies.

| Selection attempts | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 1 | Pattern arity for material all constructor |
| 02 | 1 | Implicit left conjunct could not be inferred |
| 03 | 0 | Nonempty subsets and their selector, two closed reports |
| 04--05 | 1 | Fiber extensionality context membership unresolved |
| 06 | 0 | Selector, fiber existence and uniqueness, five reports |
| 07--09 | 1 | Fiber shift hidden by uninstantiated predicate/scope |
| 10 | 0 | Power/subset/choice and inhabited-fiber derived rules |
| 11 | 1 | Selected predicate renaming under exact-membership iff |
| 12 | 1 | Existential-elimination hypothesis needed an explicit type |
| 13 | 1 | Patch matched an earlier proof; undefined later selectedF |
| 14 | 1 | Uninferable contextual placeholder in change |
| 15 | 0 | Selected-value proof |
| 16 | 1 | Nested shifted fiber hypothesis not syntactically exposed |
| 17 | 1 | Temporary diagnostic Show used as a tactic, not command |
| 18--20 | 1 | Same nested shifted hypothesis, including its mapped context |
| 21 | 1 | Fiber fixed; corresponding shifted application unresolved |
| 22 | 0 | Selected uniqueness, seven reports |
| 23 | 0 | Generic selected renaming/introduction; logic also rebuilt |
| 24 | 1 | An unknown implication premise inferred the wrong hypothesis |
| 25 | 0 | Selected totality, eight reports |
| 26 | 1 | Bounded embedding shift needed unfolding |
| 27 | 1 | Bounded fiber translation needed explicit reduction |
| 28 | 0 | Internal bounded fiber/selected equivalences, ten reports |
| 29 | 0 | Bounded totality, correctness and uniqueness, 13 reports |
| 30 | 1 | Quantified laws needed the shifted selector-domain index |
| 31 | 0 | Universal output laws and Separation, 15 reports |

No timeout or interrupted compiler process. Debug commands were removed.
No admission, new axiom, assumed goal, changed rule, erased annotation,
unsafe cast or disabled guard/universe/positivity check.

## Fresh model compilation and public types

mktemp -d /tmp/pts-rk-material-selection-fresh.XXXXXX allocated
/tmp/pts-rk-material-selection-fresh.xXoZBE. Command:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-selection-fresh.xXoZBE --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-material-selection-fresh.log 2>&1
```

Fresh build exits 0 with 744 closed source-level assumption reports. The
public-type audit uses those same fresh objects:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories PTSrk -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-selection-fresh.xXoZBE/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-selection-2026-10-15/AUDIT.v > /tmp/pts-rk-material-selection-types.log 2>&1
```

Exit 0. AUDIT.v checks all 19 new audited endpoints and the unchanged original
typing-soundness theorem with implicit arguments exposed, and prints 20
closed transitive assumption reports. The original theorem retains the
ORIGINAL RankSorts, Typing.typ, Preservation.wf and supplied-model premises.

## Recursive kernel checks

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories PTSrk -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialLogic PTSrkModel.MaterialBoundedSelection > /tmp/pts-rk-material-selection-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-selection-core-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories PTSrk -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-selection-fresh.xXoZBE/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialLogic PTSrkModel.MaterialBoundedSelection PTSrkModel.ModelSoundness > /tmp/pts-rk-material-selection-model-kernel.log 2>&1
```

All three exit 0, retaining only the identical upstream context-level
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep dependency.
No unsafe fixpoints, type-in-type or assumed positivity. These context
inventories are distinct from the closed per-theorem assumption reports.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-selection-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-selection-ci.log 2>&1
```

Exit 0. Actionlint and all 198 local stages pass, including pristine upstream
723cf2ec61c737ae82ba33d2e7db44f650122b0e and new stages
06zzbzg-material-logic and 06zzbzh-material-bounded-selection. No stage removed
or weakened; no hosted CI result is claimed. Worktree CI may reuse caches;
the separate absolute-directory compilation provides fresh evidence.

## Integrity checks

```sh
git diff --exit-code -- 'theories/*.v' ':!theories/*/*.v' theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
git diff --cached --stat
git diff --stat 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
```

These pass; cached diff remains empty and original core sources match
pristine upstream exactly. New sources are additionally scanned
for admissions, new axioms and disabled checks. Raw historical logs retain
their original whitespace. All work remains local and uncommitted.
