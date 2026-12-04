# Internal original pairs and Cartesian products — 2026-10-15

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. Previous dirty work,
intent-to-add files, user logs/ and .lia.cache are preserved. No staging,
commit or push requested or performed; cached diff remains empty.

## Exact proof boundary

MaterialPairs constructs actual MaterialSetTheory.derives MaterialZermelo.BZC
proofs for the ORIGINAL ordered pair {{x},{empty,{y}}}. It proves existence,
injectivity, uniqueness, agreement of bounded and exact pair clauses, and
the original application/membership law. The inner {empty,{y}} is not a
singleton, without using Foundation. Extensionality proves uniqueness.
No native Couple_inj or semantic completeness theorem replaces a deduction.

MaterialCartesian bounds pairs over arbitrary sets. For base A, form
Q=Power A, R=Power Q, U={Q,R}, D=Union U, B=Power D. Empty and singleton
components lie in Q, the inner pair in R, the outer pair in B. Mixing Q
and R inside D avoids assuming that arbitrary A is transitive or that its
powersets are cumulative. For X,Y first take A=Union {X,Y}. This is a fixed
finite construction, not Replacement or a collected hierarchy. A literal
bounded-Separation instance supplies the Cartesian product, with exact
membership and application laws, including empty inputs and no junk edges.
Neither module uses Choice, GCH, a hierarchy or a native semantic theorem.

Representative unconditional theorem types (all indices universally
quantified; complete types and implicit arguments are retained in
pts-rk-material-cartesian-types.log):

```coq
ordered_pair_exists n (x y : Fin n) :
  derives BZC n nil (ex (ordered_pairF fzero (fsucc x) (fsucc y))).

ordered_pair_injective n (e e' x x' y y' : Fin n) :
  derives BZC n nil
    (impl (ordered_pairF e x y) (impl (ordered_pairF e' x' y')
      (impl (equal e e') (conj (equal x x') (equal y y'))))).

ordered_pair_application n (e g x y : Fin n) :
  derives BZC n nil (impl (ordered_pairF e x y)
    (iffF (applicationF g x y) (member e g))).

cartesian_exists n (X Y : Fin n) :
  derives BZC n nil (ex (cartesianF fzero (fsucc X) (fsucc Y))).

cartesian_application n (C X Y x y : Fin n) :
  derives BZC n nil (impl (cartesianF C X Y)
    (iffF (applicationF C x y) (conj (member x X) (member y Y)))).
```

These prove pair/Cartesian prerequisites, NOT the full material model
soundness theorem. Still to derive internally: bounded relation graph
collection and its application/function laws, selected denotation-family
graphs, the bridge to union-valued applyValueF, semantic validity transport,
soundness/normalization and cardinal/GCH/hierarchy bridges. No completed
BZC + GCH + V_(omega+omega) reduction or bare-BZC promotion is claimed.

## Source identity and environment

| Source | Lines | SHA-256 |
| --- | --- | --- |
| MaterialPairs.v | 438 | 2efed769ab99472ceb817ddbadc58187183b469edd0dea6525d511aa4aabf79b |
| MaterialCartesian.v | 331 | a18f65d7c53cd5155b68eb38d4bef0dcc52ea42d5e4712231f0e2aad22476810 |

Commands run from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- rocq -v
opam exec --switch=pts-rk-ci -- dune --version
shasum -a 256 theories/ZFC_model/MaterialPairs.v theories/ZFC_model/MaterialCartesian.v
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-pairs-baseline.log 2>&1
```

Baseline exits 0, cached. Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2, Dune 3.23.1, opam 2.6.1. Full inventory in versions.log.
No installation or toolchain configuration change.

## Incremental compiler evidence

Each attempt runs the following command with NN replaced by its number:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialPairs.vo > /tmp/pts-rk-material-pairs-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialCartesian.vo > /tmp/pts-rk-material-cartesian-NN.log 2>&1
```

| Pair attempts | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 0 | Unordered pairs and singletons; three closed reports |
| 02 | 1 | Projection tactic did not expose named component conjunction |
| 03 | 0 | Components injectivity; four closed reports |
| 04 | 1 | Branch tactic applied to both disjunction-elimination goals |
| 05 | 0 | Bounded pair bridge and original pair introduction; six reports |
| 06 | 0 | Original ordered-pair existence and injectivity; eight reports |
| 07 | 0 | Positional context-membership receipts; eight reports |
| 08 | 0 | Uniqueness and original application law; 14 reports |
| 09 | 0 | Final source, explicit witness-block receipts; 14 reports |

| Cartesian attempts | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 0 | Union/power/subset and component-bound lemmas; six reports |
| 02 | 0 | Uniform pair bounds over arbitrary sets; nine reports |
| 03 | 0 | Exact Cartesian products by bounded Separation; 13 reports |
| 04 | 1 | Unfixed implication premise inferred an entire conjunction |
| 05 | 0 | Fix theorem first, then premises; application law, 14 reports |

Diagnostic profiling commands, before final proof-search optimization:

```sh
opam exec --switch=pts-rk-ci -- timeout 60 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-pairs-profile.vo theories/ZFC_model/MaterialPairs.v > /tmp/pts-rk-material-pairs-profile-01.log 2>&1
mktemp -d /tmp/pts-rk-material-pairs-profile.XXXXXX
opam exec --switch=pts-rk-ci -- timeout 60 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-pairs-profile.wcfv0h/MaterialPairs.vo theories/ZFC_model/MaterialPairs.v > /tmp/pts-rk-material-pairs-profile-02.log 2>&1
```

Profile 01 exits 1 because the output basename did not match the source.
Profile 02 exits 124 at its 60s diagnostic limit; the complete original
attempt 06 already passed within 180s. It exposed 43.822s spent reconstructing
one component block. Fixed witness-position receipts replace broad shifted
context comparisons in the final source. This changes proof search only,
not a rule or statement. No admission, axiom, unsafe cast, disabled check,
erased annotation or target-assuming hypothesis. No manual interruption.

## Fresh model compilation and public types

mktemp -d /tmp/pts-rk-material-cartesian-fresh.XXXXXX allocated
/tmp/pts-rk-material-cartesian-fresh.wwzVOo. Commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-cartesian-fresh.wwzVOo --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-material-cartesian-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/theories PTSrk -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-cartesian-fresh.wwzVOo/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-cartesian-2026-10-15/AUDIT.v > /tmp/pts-rk-material-cartesian-types.log 2>&1
```

Both commands exit 0. Fresh model compilation prints 772 closed reports;
the explicit public-type audit prints 30 closed transitive reports.
AUDIT.v checks all
28 new endpoints, the existing bounded selection laws and original typing
soundness with implicit arguments exposed. The original soundness theorem
retains original RankSorts, Typing.typ, Preservation.wf and supplied-model
premises; printing a closed report does not discharge those premises.

## Recursive kernel checks

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/theories PTSrk -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialPairs PTSrkModel.MaterialCartesian PTSrkModel.ModelSoundness > /tmp/pts-rk-material-cartesian-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-cartesian-fresh.wwzVOo/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-cartesian-core-kernel.log 2>&1
```

Both checks exit 0. Context inventories retain only the identical upstream
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep dependency.
No unsafe fixpoints, type-in-type or assumed positivity. Context inventories
and closed per-theorem Print Assumptions are different checks. Original core
sources match pristine upstream exactly.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-cartesian-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-cartesian-ci.log 2>&1
```

Exit 0. Actionlint and all 200 stages pass, including pristine upstream
723cf2ec61c737ae82ba33d2e7db44f650122b0e and new stages
06zzbzi-material-pairs and 06zzbzj-material-cartesian. No stage removed or
weakened; no hosted CI result claimed. Worktree CI may reuse caches; the
separate absolute-directory compilation supplies fresh evidence.

## Integrity and continuation

```sh
git diff --exit-code -- 'theories/*.v' ':!theories/*/*.v' theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
git diff --exit-code 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
git diff --cached --stat
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
```

These pass; cached diff is empty. Scoped git diff --check and new-file
trailing-whitespace/admission/unsafe-check scans pass. Original kernel,
arithmetic, normalization and vendor sources remain unchanged. Source hashes
above identify the proof versions submitted to the fresh build. Preserve
all earlier evidence/logs.

Raw evidence is copied without overwriting old files. Incremental, profiling,
baseline, fresh, type, kernel and CI logs retain their original
pts-rk-material-* basenames in this directory; versions.log, stages.tsv,
upstream-commit.txt, 01-upstream.log, both new stage logs and ci-result.txt
are copied from the full local CI diagnostic directory. No historical raw
log paths are rewritten.

Next goal: use cartesian_exists and bounded Separation to collect an arbitrary
syntactically bounded relation graph, then prove exact original application
and no-junk/function laws. Compose with MaterialBoundedSelection for the
selected graph and prove its applyValueF bridge before using it for internal
denotation-family choice. Next exact baseline command:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
