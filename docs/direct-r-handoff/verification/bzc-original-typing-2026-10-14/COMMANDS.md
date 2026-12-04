# Bounded original typing and context well-formedness — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding user changes,
logs/ and .lia.cache are preserved. No commit/push was requested in this turn;
the index remains empty and all changes remain local and uncommitted.

BoundedTypingRules.v and BoundedTyping.v certify all six ORIGINAL RankSorts
Typing.typ rules, reconstructing native derivations from arbitrary accepted
codes and proving completeness for every original derivation. A finite
height counter strictly decreases in recursive premises. All annotated
syntax, context lookup, substitution and conversion are original operations,
certified by their existing complete formulas, not replacement tables/checkers.
BoundedWellFormed.v certifies inhabitation of original Preservation.wf, whose
judgment lives in Type. Its recursion measure is context length. Both final
formulas certify their least relations inside Power H; both candidate-existence
instances are actual material BZC deductions.

BoundedDenotationRanks.v certifies uniform domain/family rank bounds by
bounded quantification over omega_codes, Power omega_codes, decoded domains
and universes. It uses the actual bounded universe and decoder graphs.
There is no native family predicate or fixed numerical rank bound parameter.

Agreement retains supplied transitivity/omega/envelope bounds, not Choice,
GCH or original soundness premises. These native Ens metatheorems do NOT
complete semantic validity, the full denotation operator, its least-closure
agreement, or the internal material BZC soundness/cardinal/hierarchy translation.
No promotion to bare BZC + GCH is claimed.

## Source identity and environment

Command:

```sh
shasum -a 256 theories/ZFC_model/BoundedTypingRules.v theories/ZFC_model/BoundedTyping.v theories/ZFC_model/BoundedWellFormed.v theories/ZFC_model/BoundedDenotationRanks.v
```

| Source | SHA-256 |
| --- | --- |
| BoundedTypingRules.v | ce1820672f62f0d4a556668b1ee11ce120ab7bf41a1076e3950fd305e71b7b9f |
| BoundedTyping.v | 5a5d1b8357c541cba73ae98ad3e575c51ca9806ed7788d317b17ccef1e39e757 |
| BoundedWellFormed.v | 48efcac113245654fb74a96aceacdc0e53de6feaf57caa955397f22c97f860e8 |
| BoundedDenotationRanks.v | 2c10e1de61cb67f79b888ea38563316c506eb3828baf9a44a84a764746741349 |

Commands from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-typing-baseline.log 2>&1
```

Baseline exit 0, cached; baseline.log is empty, not fresh assumption evidence.
Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1, opam 2.6.1. versions.log retains the actual CI inventory.
No toolchain installation or modification was performed.

## Incremental compilation

For typing attempts NN below, the exact command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedTyping.vo > /tmp/pts-rk-bounded-typing-NN.log 2>&1
```

| NN | Exit | First error or result |
| --- | --- | --- |
| 01 | 0 | Bounded rank arithmetic; three closed reports |
| 02 | 0 | Nodes, formula instantiation and case definitions; seven closed reports |
| 03 | 1 | Nonexistent CV.BR.params in a simplification list, line 361 |
| 04 | 0 | Correctness of all six cases; eight closed reports |
| 05 | 1 | After splitting Rules from Typing: missing closing parenthesis, line 45; Rules passes |
| 06 | 130 | Explicitly terminated a slow setoid rewrite, not a timeout or compiler rejection |
| 07 | 1 | Extra closing bracket in an intros pattern, line 96 |
| 08 | 0 | Least-closure wrappers; three closed reports |
| 09 | 0 | Native derivation reconstruction and soundness; six closed reports |
| 10 | 0 | All-derivation completeness and final formula; 12 reports, 11 distinct endpoints |

After attempt 04, the eight earlier endpoints moved unchanged into
BoundedTypingRules.v. After attempt 10, the duplicate Print Assumptions line
was removed. This print-only edit is covered by the final fresh audit.

The diagnostic profile used the fresh output directory allocated by
mktemp -d /tmp/pts-rk-typing-profile.XXXXXX:

```sh
opam exec --switch=pts-rk-ci -- timeout 60 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-typing-profile.iUyOMO/BoundedTyping.vo theories/ZFC_model/BoundedTyping.v > /tmp/pts-rk-typing-profile-01.log 2>&1
```

After read-only process inspection identified the exact owned processes,
kill -TERM 34917 34982 explicitly stopped the slow build/profile (exits
130/143). The profile stopped before setoid_rewrite E in typing_cases_correct;
direct equivalence applications replace that expensive traversal. Neither
command timed out; no checking flag or theorem premise was changed.

The well-formedness command:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedWellFormed.vo > /tmp/pts-rk-bounded-well-formed-01.log 2>&1
```

Exit 0; eight closed reports.

For the uniform-rank attempts NN below:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedDenotationRanks.vo > /tmp/pts-rk-bounded-denotation-ranks-NN.log 2>&1
```

| NN | Exit | First error or result |
| --- | --- | --- |
| 01 | 1 | Finite-environment unification did not instantiate family_values_formula_correct, line 71 |
| 02 | 1 | Finite-environment goal not simplified to r h, line 74 |
| 03 | 1 | Reflexive eq_rect blocked rewriting r D, line 77 |
| 04 | 1 | Same error, with Show recording the unreduced finite environment |
| 05 | 0 | Explicit instantiation and reflexive eq_rect reduction; three closed reports |

The temporary Show and an unused local abbreviation are absent from the
final source. No axiom, admission, changed PTS rule or disabled check was
introduced. All compiler errors and successful incremental outputs are kept
with their original basenames in this directory.

## Fresh audit and public types

mktemp -d /tmp/pts-rk-typing-fresh.XXXXXX allocated
/tmp/pts-rk-typing-fresh.DM7TJl. The fresh model audit command is:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-typing-fresh.DM7TJl --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-typing-fresh.log 2>&1
```

Exit 0, with 679 closed source-level reports, including 30 distinct endpoints
in the four new modules. The explicit public-type audit uses the same fresh
objects:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/vendor/zfc ZFC -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/theories PTSrk -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-typing-fresh.DM7TJl/AUDIT.vo docs/direct-r-handoff/verification/bzc-original-typing-2026-10-14/AUDIT.v > /tmp/pts-rk-typing-types.log 2>&1
```

Exit 0. types.log contains full public types and 31 closed transitive reports:
the 30 new endpoints plus original model soundness. In particular,
original_typing_formula_correct equates holds of the bounded typing_formula
on original codes with original Typing.typ at RankSorts. The reconstruct
variant starts with arbitrary accepted context/term/type codes and produces
native witnesses and a genuine original derivation. original_wf_formula_correct
characterizes inhabited original Preservation.wf, not a replacement relation.
The uniform-family theorem characterizes existence of numerical domain/fiber
ranks through bounded set codes and the original decoder. All final agreement
statements quantify explicit supplied hierarchy bounds; none assumes the
agreement or model soundness result to be proved. Both candidate-existence
theorems conclude actual derives BZC statements for bounded Separation.

## Recursive kernel checks and upstream comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/vendor/zfc ZFC -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/theories PTSrk -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedTypingRules PTSrkModel.BoundedTyping PTSrkModel.BoundedWellFormed PTSrkModel.BoundedDenotationRanks PTSrkModel.ModelSoundness > /tmp/pts-rk-typing-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-typing-fresh.DM7TJl/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-typing-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log have the identical context-level
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep dependency
of unchanged upstream. There are no unsafe fixpoints, type-in-type dependencies
or assumed positivity. This context inventory differs from the closed
per-theorem reports. The full CI separately rebuilds pristine upstream and
prints its closed source-level report. Usual physical/logical load-path
remapping warnings are retained verbatim. No new axiom/admission/disabled check.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-original-typing-2026-10-14" bash tools/check-local-ci.sh > /tmp/pts-rk-typing-ci.log 2>&1
```

Exit 0. Actionlint and all 189 stages pass, including pristine upstream
723cf2ec61c737ae82ba33d2e7db44f650122b0e and the four new stages
06zzbz5-bounded-typing-rules, 06zzbz6-bounded-typing,
06zzbz7-bounded-well-formed and 06zzbz8-bounded-denotation-ranks.
No stage was removed or weakened. Worktree stages may reuse cached objects;
the separate absolute-build-directory audit supplies fresh assumption output.
No hosted CI result is claimed. ci.log, ci-result.txt, stages.tsv and versions.log
retain actual outputs.

## Integrity checks

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
awk '/[[:blank:]]$/ {print FILENAME ":" FNR; bad=1} END {exit bad}' theories/ZFC_model/BoundedTypingRules.v theories/ZFC_model/BoundedTyping.v theories/ZFC_model/BoundedWellFormed.v theories/ZFC_model/BoundedDenotationRanks.v docs/direct-r-handoff/verification/bzc-original-typing-2026-10-14/AUDIT.v docs/direct-r-handoff/verification/bzc-original-typing-2026-10-14/COMMANDS.md
git diff --cached --stat
```

All exit 0; the cached diff is empty. The separate whitespace check covers
new untracked files, which git diff omits. Historical raw log whitespace is
retained. Existing user logs/ and .lia.cache were preserved, not committed.
No original kernel/arithmetic/normalization/vendor source was changed.

## Next obligation

Compose the complete bounded denotation rule operator from the checked
scoped-code, original typing/wf, family, uniform-rank and semantic-operation
certificates. Prove agreement of its least closure on original typed valid
valuations, then internalize the soundness/normalization and material
cardinal/GCH/hierarchy bridges. Neither ambient native graph agreement nor
bounded output alone supplies these internal proofs. The whole-model BZC +
GCH + V_(omega+omega) reduction remains OPEN. Dropping hierarchy existence
is a later question; the relative model obstructs the collected envelope,
not every possible class interpretation in bare BZC + GCH.

Next baseline command in the pinned environment (may reuse the cache):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
