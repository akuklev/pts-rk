# Bounded scoped syntax reconstruction — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding user changes,
logs/ and .lia.cache are preserved. No commit/push was requested in this turn;
the index remains empty and all changes remain local and uncommitted.

BoundedScoping.v certifies ORIGINAL annotated Term nat n, Ctx nat n and
H-valued Fin n -> Ens valuation tuples. Its soundness proofs reconstruct
native witnesses from arbitrary accepted set codes, not merely from two
already-native inputs. The term closure uses finite depth budgets; context
and valuation closures use tuple lengths. No native syntax table, external
normalization bound, class choice, or replacement typing relation is assumed.
All auxiliary least relations are quantified and certified by bounded formulas.

This does NOT complete original typing/derivation and semantic-validity guards,
the complete denotation operator, its least-closure agreement, or the internal
material BZC soundness/cardinal/hierarchy translation. No promotion to bare
BZC + GCH is claimed. Candidate-existence instances have actual material BZC
deductions; native agreement theorems are not themselves internal BZC proofs.

## Source identity and environment

Command: shasum -a 256 theories/ZFC_model/BoundedScoping.v.
SHA-256: b6d18b1ec4617d0f2dd1143935ea62e684e0ce658d6f6ff5d9c4406fcb85dbfc.

Commands from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-scoping-baseline.log 2>&1
```

Baseline exit 0, cached; baseline.log is empty and is not fresh assumption
evidence. Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2, Dune 3.23.1, opam 2.6.1. versions.log retains the actual CI
inventory. No toolchain installation or modification was performed.

## Incremental compilation

For each NN below, the exact command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedScoping.vo > /tmp/pts-rk-bounded-scoping-NN.log 2>&1
```

| NN | Exit | First error or result |
| --- | --- | --- |
| 01 | 1 | finite_subset_omega missing from imports, line 51 |
| 02 | 0 | Scoped variable/constructor guards and native term reconstruction; three reports |
| 03 | 1 | lia could not instantiate an intermediate max-bound witness, line 255 |
| 04 | 0 | All-term completeness and final bounded term formula; eight reports |
| 05 | 0 | Context reconstruction/completeness and final bounded formula; 15 reports |
| 06 | 0 | Valuation reconstruction/completeness and final bounded formula; 22 reports |

The missing CodeHierarchyBounds import and explicit Nat.le_max_l/r witnesses
fix the actual compiler errors. No theorem premise, PTS rule or checking flag
was weakened. There were no timeouts or interrupted builds in this checkpoint.
Raw outputs retain their original basenames in this directory.

## Fresh audit, public types and assumptions

mktemp -d /tmp/pts-rk-scoping-fresh.XXXXXX allocated
/tmp/pts-rk-scoping-fresh.bnWklw. Commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-scoping-fresh.bnWklw --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-scoping-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/vendor/zfc ZFC -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/theories PTSrk -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-scoping-fresh.bnWklw/AUDIT.vo docs/direct-r-handoff/verification/bzc-scoped-syntax-2026-10-14/AUDIT.v > /tmp/pts-rk-scoping-types.log 2>&1
```

Both exit 0. fresh.log has 649 closed source-level reports, including 22
for BoundedScoping. types.log contains full public types and 23 closed
transitive reports: those 22 endpoints plus original model soundness.
Soundness of the three new closures needs no hierarchy, Choice, GCH, original
typing soundness or syntax-table premise. Completeness retains explicit
transitivity/omega/supplied-envelope bounds, used only to bound codes/nodes.

In particular, original_term_formula_correct equates holds of term_formula
at ANY set code t and numeral n with existence of x : original Term nat n
such that EQ t (term_code x). The analogous context theorem reconstructs
Ctx nat n; original_valuation_formula_correct reconstructs Fin n -> Ens with
every entry in H. Lambda annotations are retained. These are all-scope
theorems, not finite examples. Each final formula certifies its own auxiliary
relations inside Power H. All three candidate-existence theorems conclude
actual derives BZC statements for their bounded-Separation instances.

## Recursive kernel checks and upstream comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/vendor/zfc ZFC -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/theories PTSrk -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedScoping PTSrkModel.ModelSoundness > /tmp/pts-rk-scoping-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-scoping-fresh.bnWklw/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-scoping-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log retain only the identical
context-level Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep
dependency of unchanged upstream. There are no unsafe fixpoints, type-in-type
dependencies or assumed positivity. This context inventory differs from the
closed per-theorem reports. No axiom/admission or disabled check was introduced.
The usual physical/logical load-path remapping warnings are retained verbatim.

## Full local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-scoped-syntax-2026-10-14" bash tools/check-local-ci.sh > /tmp/pts-rk-scoping-ci.log 2>&1
```

Exit 0. Actionlint and all 185 stages pass, including pristine upstream at
723cf2ec61c737ae82ba33d2e7db44f650122b0e and the new
06zzbz4-bounded-scoping stage. No stage was removed or weakened. Worktree
stages may reuse cached objects; the separate absolute-build-directory audit
supplies fresh assumption output. No hosted CI result is claimed.
ci.log, ci-result.txt, stages.tsv and versions.log retain actual outputs.

## Integrity and next obligation

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
awk '/[[:blank:]]$/ {print FILENAME ":" FNR; bad=1} END {exit bad}' theories/ZFC_model/BoundedScoping.v docs/direct-r-handoff/verification/bzc-scoped-syntax-2026-10-14/AUDIT.v docs/direct-r-handoff/verification/bzc-scoped-syntax-2026-10-14/COMMANDS.md
```

All exit 0. The separate whitespace check includes new untracked source,
which git diff omits. Historical raw logs retain their original whitespace;
logs/ and .lia.cache are preserved, not staged or committed. No unrelated
source, generated proof object or toolchain file was added to the patch.

Next exact goal: a bounded positive closure encoding original RankSorts
Typing.typ/wf derivations, using these scoped-code guards and checked original
Context.index, substitution and conversion. Do not replace Typing.typ with
a checker or assume semantic validity/soundness to prove it. After that,
assemble the complete denotation operator and prove its least-closure agreement;
translate soundness and the material cardinal/GCH/hierarchy bridges. These
whole-model obligations remain OPEN. A possible later class interpretation
in bare BZC + GCH is not ruled out by the collected-envelope obstruction.

Next baseline command in the pinned environment (may reuse the cache):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
