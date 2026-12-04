# Bounded denotation least-relation agreement — 2026-10-15

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding user changes,
intent-to-add files, logs/ and .lia.cache are preserved. No commit/push was
requested; all work remains local and uncommitted, with an empty cached diff.

## Exact theorem boundary

BoundedDenotationSoundness.v proves that membership in the actual bounded
least relation yields ORIGINAL denotation for original annotated terms and
H-valued valuations. This direction needs no original typing/wf, valid
valuation or semantic-soundness premise. Internal lambda/application typing
witnesses are reconstructed from the complete bounded original typing
formula. All recursive code and valuation transports preserve actual values.

The proof uses an unrestricted native comparison predicate, separated from
H, whose closure is PROVED from the one-step soundness lemmas. This subset
is only an Ens metatheoretic device. Its Comp is NOT certified as material
bounded Separation, is NOT the actual denotation definition, and is not
assumed as a relation parameter. The model's actual relation remains the
previously certified positive least closure in BoundedDenotationRules.

BoundedDenotation.v proves completeness by induction on GraphDenotation for
every original typed term under a valid valuation. Original typing inversions
and the proved ambient rank/membership soundness provide uniform family
ranks and H-value bounds. All five constructors and equality closure enter
the actual bounded least relation. No set of native derivation trees or
bounded derivation-height hypothesis is assumed.

The principal theorem, under the same explicit supplied-model parameters, is:

```coq
original_denotation_formula_correct n (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T ->
  valid_valuation H s G rho ->
  (holds DR.judgment_formula
     (DR.judgment_env H s (DC.judgment_code G rho t v)) <->
   Denotation.denotes H s n G rho t v).
```

The explicit model parameters are a transitive W, omega_codes included in W,
a supplied tower_envelope W H, classical logic, cardinal_comparability,
infinite_powerset_gap, family_choice, and selects_global_witnesses H s.
No agreement or soundness theorem is an additional premise. The iff is at
the SAME value, not merely the same decoded carrier. The complete types are
printed in types.log, with implicit arguments exposed for this theorem,
bounded_original_typing_sound, and original ModelSoundness.original_typing_sound.

bounded_original_typing_sound repackages the proved ambient theorem with
bounded-formula denotation witnesses for both the term and its type. Its
native validity and explicit model premises remain. It is NOT an internal
material BZC soundness deduction. Native comparison separation, native
induction and ambient graph/soundness proofs do not supply that translation.
No completed BZC + GCH + V_(omega+omega) reduction or removal of hierarchy
existence is claimed.

## Source identity and environment

Command:

```sh
shasum -a 256 theories/ZFC_model/BoundedDenotationSoundness.v theories/ZFC_model/BoundedDenotation.v
```

| Source | SHA-256 |
| --- | --- |
| BoundedDenotationSoundness.v | febdff6ee4b83ce7409674f721c99a624e0c3ce78c95ac9220a2adc1b9097e47 |
| BoundedDenotation.v | 67146782764045d18d5712fd77a007e033ed8fe1ae8d4de98e7ecf2bbdf68208 |

All commands run from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- rocq -v
opam exec --switch=pts-rk-ci -- dune --version
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-denotation-agreement-baseline.log 2>&1
```

All exit 0. Baseline cached; baseline.log is empty, not fresh assumption
evidence. Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2, Dune 3.23.1, opam 2.6.1. versions.log preserves the full actual
CI inventory. No toolchain installation or modification.

## Incremental soundness builds

For NN below, the exact command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotationSoundness.vo > /tmp/pts-rk-denotation-soundness-NN.log 2>&1
```

| NN | Exit | Result |
| --- | --- | --- |
| 01 | 0 | Code injectivity, recursive/family transport and original typing reconstruction |
| 02 | 0 | Product/lambda/application and combined case soundness, four closed reports |
| 03 | 0 | Full least-relation and formula soundness, nine closed reports |

## Incremental completeness and agreement builds

For NN below, the exact command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotation.vo > /tmp/pts-rk-denotation-agreement-NN.log 2>&1
```

| NN | Exit | First error or result |
| --- | --- | --- |
| 01 | 1 | Cannot infer scope of valuation_code in scopes_native, line 39 |
| 02 | 0 | Explicit rho/term scope annotations; native branch completeness builders |
| 03 | 1 | Missing ProductWitnesses import for product_code_rank, line 205 |
| 04 | 1 | Cannot infer T in relation_complete, line 273 |
| 05 | 0 | Explicit T instantiation; all five final theorems, five closed reports |

Every actual compiler error was corrected before further implementation.
All failed and successful outputs are retained under their original basenames.
No timeout, explicit interruption, axiom, admission, changed PTS rule,
annotation erasure or disabled check occurred in this checkpoint.

## Fresh model audit

mktemp -d /tmp/pts-rk-denotation-agreement-fresh.XXXXXX allocated
/tmp/pts-rk-denotation-agreement-fresh.LsauZ7. Command:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-denotation-agreement-fresh.LsauZ7 --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-denotation-agreement-fresh.log 2>&1
```

Exit 0, with 708 closed source-level reports, including all 14 new audited
endpoints. The explicit public-type audit uses the same fresh objects:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/vendor/zfc ZFC -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/theories PTSrk -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/AUDIT.vo docs/direct-r-handoff/verification/bzc-denotation-agreement-2026-10-15/AUDIT.v > /tmp/pts-rk-denotation-agreement-types.log 2>&1
```

Exit 0. types.log prints the complete public types and 15 closed transitive
reports (14 new audited endpoints plus original model soundness). Implicit
argument printing exposes original Typing.typ and Ranks.RankSorts in the
main equivalence and soundness statements. There is no hidden agreement
hypothesis; supplied model parameters and native validity remain explicit.

## Recursive kernel checks

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/vendor/zfc ZFC -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/theories PTSrk -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedDenotationSoundness PTSrkModel.BoundedDenotation PTSrkModel.ModelSoundness > /tmp/pts-rk-denotation-agreement-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-denotation-agreement-fresh.LsauZ7/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-denotation-agreement-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log retain only the identical
context-level Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep
dependency of unchanged upstream. There are no unsafe fixpoints, type-in-type
dependencies or assumed positivity. This context inventory differs from the
closed per-theorem reports. Full local CI separately rebuilds pristine
upstream. Physical/logical load-path remapping warnings are retained verbatim.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-denotation-agreement-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-denotation-agreement-ci.log 2>&1
```

Exit 0. Actionlint and all 193 stages pass, including pristine upstream
723cf2ec61c737ae82ba33d2e7db44f650122b0e and new stages
06zzbzb-bounded-denotation-soundness and 06zzbzc-bounded-denotation.
No stage was removed or weakened. Worktree stages may reuse cached objects;
the separate absolute-build-directory audit supplies fresh assumption output.
No hosted CI result is claimed. ci.log, ci-result.txt, stages.tsv, versions.log,
upstream-commit.txt, 01-upstream.log and both new stage logs are retained.

## Integrity checks

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
awk '/[[:blank:]]$/ {print FILENAME ":" FNR; bad=1} END {exit bad}' theories/ZFC_model/BoundedDenotationSoundness.v theories/ZFC_model/BoundedDenotation.v docs/direct-r-handoff/verification/bzc-denotation-agreement-2026-10-15/AUDIT.v docs/direct-r-handoff/verification/bzc-denotation-agreement-2026-10-15/COMMANDS.md
git diff --cached --stat
```

All checks exit 0 after final documentation edits; the cached diff is empty.
The explicit whitespace check covers new files omitted by git diff.
Original kernel/arithmetic/normalization/vendor sources remain unchanged.
Historical raw log whitespace is retained.
The new source/admission/check-bypass scan is clean; the only matching Axioms
token is the existing ZFC library import. No user logs or caches are staged.

## Next exact obligation

Define bounded semantic validity on the already certified context/valuation
codes, and prove native agreement with original valid_valuation by context
induction. Each declaration's denotation must use the actual bounded formula,
not an arbitrary native predicate. Compose the now-certified denotation
predicate with BoundedFormulaSelection.bounded_formula_set_choice to replace
the original DenotationChoice/PairedChoice arbitrary-P separation path on
typed valid families. Preserve all actual selected values and bounds.

Then internalize soundness/normalization and the cardinal/GCH/hierarchy
bridges in the independent material theory. The native comparison subset in
this checkpoint is NOT one of these internal derivations. Weak injection-gap
GCH must not silently acquire ordinal-cardinal existence principles. The
same construction's hierarchy-augmented reduction remains the immediate
target; removal of hierarchy existence is later.

Next baseline command in the pinned environment (may reuse caches):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
