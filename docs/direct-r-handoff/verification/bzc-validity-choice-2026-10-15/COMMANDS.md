# Bounded semantic validity and formula-defined choice — 2026-10-15

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding changes,
intent-to-add files, logs/ and .lia.cache are preserved. No staging, commit
or push requested or performed. The user interrupted after the successful
validity build; no compiler process was interrupted. Work resumed at choice,
without restarting or redoing the proved validity lemmas.

## Exact proof boundary

BoundedDenotationInterface.v supplies composable raw-field denotation and
decoded-membership formulas. Its denotation formula quantifies and certifies
the actual least relation internally, never taking a native relation table
as data. The decoded-membership formula uses the actual bounded decoder.

BoundedSemanticValidity.v defines a positive least closure on triples of
scope, context and valuation codes. Extension requires recursive prefix
validity, the bounded denotation certificate for the declaration, and decoded
membership for the new value. Context and valuation scoping are checked.
The final formula certifies every auxiliary relation inside Power H.
Its candidate-existence bounded-Separation instance has a material BZC proof.

Under the existing explicit model parameters, the principal theorem is:

```coq
original_validity_formula_correct n (G : Ctx nat n) rho :
  @wf nat RankSorts n G ->
  (holds validity_formula
    (formula_env H s (numeral n) (DC.context_code G) (DC.valuation_code rho)) <->
   valid_valuation H s G rho).
```

Soundness and reconstruction of arbitrary accepted codes do not require
well-formedness. Completeness on original well-formed contexts uses the proved
native rank bounds and same-value denotation agreement. Original validity
is unchanged and not strengthened with the desired soundness result.

BoundedDenotationChoice.v instantiates bounded-formula selection with actual
denotation under a binder. The extended valuation and judgment are constructed
inside the formula. Both candidate fibers and the selected graph have bounded
predicates. selected_denotation_family exposes the actual
formula_selection_graph, proves its dependent-product membership, and proves
that its values denote the original term. bounded_denotation_family_choice
obtains its subset selector from ordinary family_choice. Product and lambda
realization use these actual selected graphs. Lambda membership compatibility
follows from proved native original_membership_sound, not a new premise.

All native agreement results retain their explicit supplied model parameters:
transitive W, omega_codes included in W, tower_envelope W H, classical logic,
cardinal_comparability, infinite_powerset_gap, family_choice and a global
witness selector. No parameter assumes the new theorem. These later results
do NOT replace the earlier native soundness proof, import back into it, or
provide its internal material BZC translation. Internal selection/function-law
derivations, soundness/normalization and cardinal/GCH/hierarchy bridges remain
open. No completed BZC reduction or promotion to bare BZC + GCH is claimed.

## Source identity and environment

Command:

```sh
shasum -a 256 theories/ZFC_model/BoundedDenotationInterface.v theories/ZFC_model/BoundedSemanticValidity.v theories/ZFC_model/BoundedDenotationChoice.v
```

| Source | SHA-256 |
| --- | --- |
| BoundedDenotationInterface.v | ca7b45696408f676b20189c0438058e05bccaa250c28771295f50bea8091b0c6 |
| BoundedSemanticValidity.v | 4cb7a44e8ada1741ecb17a4ba88a94e8266e77d8e370670f52db08e6afcccb93 |
| BoundedDenotationChoice.v | 4cb9f9a51d41b35bf70f126ace43db85ae7b6eadfb6a012ee975c37df24e493f |

All commands run from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- rocq -v
opam exec --switch=pts-rk-ci -- dune --version
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-bounded-validity-baseline.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-validity-choice-resume-baseline.log 2>&1
```

All exit 0. Both baselines are cached, not fresh assumption evidence.
Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1, opam 2.6.1. versions.log preserves the full CI inventory.
No toolchain installation or configuration change.

## Incremental interface builds

For NN below, the exact command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotationInterface.vo > /tmp/pts-rk-denotation-interface-NN.log 2>&1
```

| NN | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 1 | Imported semantic applicationF shadowed bounded graph applicationF |
| 02 | 1 | Explicit extended environment needed in node formula instantiation |
| 03 | 1 | Dependent fin_match reduction obscured the model-parameter rewrite |
| 04 | 1 | Missing CardinalHierarchy import for decode |
| 05 | 1 | Dependent fin_match reduction in decoder formula rewrite |
| 06 | 0 | Three closed reports; all interface lemmas |

## Incremental validity builds

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedSemanticValidity.vo > /tmp/pts-rk-bounded-validity-NN.log 2>&1
```

| NN | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 1 | Selective import of up failed; use explicit abbreviation |
| 02 | 1 | Missing ex_iff helper; use existing bounded_exists_congr |
| 03 | 1 | Missing omega_subset_envelope import |
| 04 | 1 | Same missing import; theorem belongs to BoundedModelData |
| 05 | 0 | Rule, case, one-step and least-relation unfold lemmas |
| 06 | 1 | wf_cons explicit arguments in completeness bound |
| 07 | 1 | repeat split unfolded set equality in empty-context case |
| 08 | 0 | Eight closed reports; complete original validity agreement/reconstruction |

## Incremental choice builds

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotationChoice.vo > /tmp/pts-rk-denotation-choice-NN.log 2>&1
```

| NN | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 1 | Uninferable Prop placeholder in change; spell out original denotation |
| 02 | 0 | Four closed reports; actual bounded formula-defined family selection |
| 03 | 0 | Six closed reports; product/lambda integration added |

Every actual error was fixed before proceeding. No compiler timeout or
process interruption; no admission, new axiom, changed PTS rule, erased
annotation, unsafe cast, or disabled check. Raw logs retain their original
names, paths, and warnings.

## Fresh model audit

mktemp -d /tmp/pts-rk-validity-choice-fresh.XXXXXX allocated
/tmp/pts-rk-validity-choice-fresh.yck8Zg. Command:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-validity-choice-fresh.yck8Zg --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-validity-choice-fresh.log 2>&1
```

Exit 0, with 725 closed source-level reports, including all 17 new endpoints.
The exact public-type audit uses the same fresh objects:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/vendor/zfc ZFC -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/theories PTSrk -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-validity-choice-fresh.yck8Zg/AUDIT.vo docs/direct-r-handoff/verification/bzc-validity-choice-2026-10-15/AUDIT.v > /tmp/pts-rk-validity-choice-types.log 2>&1
```

Exit 0. types.log prints the complete public types and 18 closed transitive
reports (17 new endpoints plus original ModelSoundness). Implicit arguments
are printed for the principal declarations, exposing original RankSorts,
Typing.typ, Preservation.wf and the exact supplied-model parameters.

## Recursive kernel checks

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/vendor/zfc ZFC -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/theories PTSrk -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedDenotationInterface PTSrkModel.BoundedSemanticValidity PTSrkModel.BoundedDenotationChoice PTSrkModel.ModelSoundness > /tmp/pts-rk-validity-choice-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-validity-choice-fresh.yck8Zg/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-validity-choice-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log retain only the identical
context-level Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep
dependency. Original core sources match pristine upstream exactly, and full
CI independently rebuilds that upstream commit. No unsafe fixpoints,
type-in-type dependencies or assumed positivity. Context inventories are
distinct from the closed per-theorem reports. Load-path remapping warnings
are retained verbatim.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-validity-choice-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-validity-choice-ci.log 2>&1
```

Exit 0. Actionlint and all 196 stages pass, including pristine upstream
723cf2ec61c737ae82ba33d2e7db44f650122b0e and new stages
06zzbzd-bounded-denotation-interface, 06zzbze-bounded-semantic-validity and
06zzbzf-bounded-denotation-choice. No stage removed or weakened. Worktree
stages may reuse cached objects; the independent absolute-directory build
supplies fresh assumption evidence. No hosted CI result claimed. ci.log,
ci-result.txt, stages.tsv, versions.log, upstream-commit.txt, 01-upstream.log
and the three new stage logs are retained.

## Integrity checks

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
git diff --cached --stat
git diff --stat 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
```

These pass; the cached diff remains empty and original core sources match
pristine upstream exactly. New source files are additionally
checked for admissions/new axioms/disabled checks. Historical raw logs retain
their original whitespace. All changes remain local and uncommitted.
