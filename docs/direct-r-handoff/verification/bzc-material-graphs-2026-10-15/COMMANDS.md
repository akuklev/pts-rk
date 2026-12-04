# Internal bounded graphs and application — 2026-10-15

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. Existing dirty work,
intent-to-add files, user logs/ and .lia.cache are preserved. No staging,
commit or push requested or performed; cached diff remains empty.

## Exact proof boundary

MaterialGraphs constructs ORIGINAL MaterialSetTheory.derives MaterialZermelo.BZC
proofs of arbitrary syntactically bounded relation graph existence. A map
for the predicate's parameters is independent of its output/input slots;
explicit renaming identities preserve it under every material binder.
Separation over MaterialCartesian's actual Cartesian product gives exact
edge membership. Original ordered-pair injectivity and internal equality
transport prove the exact original application law.

No-junk, totality and uniqueness use the EXISTING BoundedBijections.graphF
and BoundedProducts.totalF/uniqueF formulas. Their material derivations give
functional graph existence for any total uniquely valued bounded relation.
Totality/uniqueness of that arbitrary source relation are explicit generic
construction premises, not an assumption of graph existence, application
correctness, PTS soundness or a native denotation table.

MaterialApplication directly analyzes the ORIGINAL BoundedApplication.applyValueF
clauses: every output member is covered by an application value, and every
member of each bounded application value is contained in the output.
Extensionality proves the union-valued output equals any actual inhabited
unique lookup value. graph_point_unique derives lookup uniqueness from the
actual graph/relational uniqueness laws; graph_application_value also derives
the value bound from graph application. No native application correctness or
semantic completeness principle is used. Neither new module needs Choice,
GCH, a supplied hierarchy, Replacement, a new rule or a new axiom.

Representative unconditional theorem types (all variables universally
quantified; full implicit types are in pts-rk-material-graphs-types-explicit.log):

```coq
graph_exists k n p (f : Fin k -> Fin n) (X Y : Fin n) :
  derives BZC n nil
    (ex (graphF p (fun i => fsucc (f i)) fzero (fsucc X) (fsucc Y))).

graph_application k n p (f : Fin k -> Fin n) (g X Y x y : Fin n) :
  derives BZC n nil (impl (graphF p f g X Y)
    (iffF (applicationF g x y)
      (conj (member x X) (conj (member y Y) (relationF p f x y))))).

functional_graph_exists k n p (f : Fin k -> Fin n) (X Y : Fin n) :
  derives BZC n nil (impl (relation_totalF p f X Y)
    (impl (relation_uniqueF p f X Y)
      (ex (conj (graphF p (fun i => fsucc (f i)) fzero (fsucc X) (fsucc Y))
        (functionF fzero (fsucc X) (fsucc Y)))))).

application_value n (W g x v y : Fin n) :
  derives BZC n nil (impl (applicationF g x v)
    (impl (member v W) (impl (value_uniqueF g x v)
      (iffF (embed_bounded (applyValueF W g x y)) (equal y v))))).

graph_application_value k n p (f : Fin k -> Fin n) (g X Y x v y : Fin n) :
  derives BZC n nil (impl (graphF p f g X Y)
    (impl (relation_uniqueF p f X Y) (impl (applicationF g x v)
      (iffF (embed_bounded (applyValueF Y g x y)) (equal y v))))).
```

These are GENERIC internal graph/function and application-value results,
not yet their composition for actual selected denotation-family graphs.
The earlier selected-output subset is not that graph. Instantiating these
proofs with the actual selected predicate, composing the selector's
applyValueF bridge and deriving material denotation-family choice remain
next. Internal validity transport, soundness/normalization and cardinal/GCH/
hierarchy bridges remain open. No completed material BZC + GCH + V_(omega+omega)
model reduction or bare-BZC + GCH promotion is claimed.

## Source identity and environment

| Source | Lines | SHA-256 |
| --- | --- | --- |
| MaterialGraphs.v | 403 | b42c0ac2ff77783dcc604a176af4426998acbb76b429eb07d224aec35015bc0d |
| MaterialApplication.v | 124 | 027baafca68589de290504331bbdcf57eb5f44ad4b7324f6fe934ef78b4a4bf2 |

Commands from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- rocq -v
opam exec --switch=pts-rk-ci -- dune --version
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-graphs-baseline.log 2>&1
shasum -a 256 theories/ZFC_model/MaterialGraphs.v theories/ZFC_model/MaterialApplication.v
```

Baseline exits 0, cached. Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2, Dune 3.23.1, opam 2.6.1. Complete inventory in versions.log.
No installation or toolchain configuration change.

## Incremental compiler evidence

Each attempt runs the command below with NN replaced by its two-digit number:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialGraphs.vo > /tmp/pts-rk-material-graphs-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialApplication.vo > /tmp/pts-rk-material-application-NN.log 2>&1
```

| Graph attempts | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 1 | Missing explicit BoundedFormulaTransport import for rename_formula |
| 02 | 0 | Graph predicate embedding and Separation instance; two closed reports |
| 03 | 1 | Contextual Cartesian proof was not shifted by existential elimination |
| 04 | 1 | Separated graph hypothesis needed its proved renaming identity |
| 05 | 1 | Nested shifted graph-existence goal needed an existential renaming identity |
| 06 | 0 | Exact graph existence; four closed reports |
| 07 | 1 | Redundant relation_rename rewrite found no matching subterm |
| 08 | 1 | Projected relation hypothesis retained its shift during graph introduction |
| 09 | 0 | Exact original application law; five closed reports |
| 10 | 0 | Original bounded no-junk/total/unique laws; eight closed reports |
| 11 | 1 | Unfixed implication premise inferred the wrong context hypothesis |
| 12 | 0 | Final source, function laws and functional graph existence; ten reports |

| Application attempts | Exit | Result / first compiler error |
| --- | --- | --- |
| 01 | 1 | Containment specialization still needed application to its membership premise |
| 02 | 0 | Original applyValueF/value iff; four closed reports |
| 03 | 0 | Final source, graph-derived uniqueness and value bound; six reports |

No timeout or interrupted compiler process. Every first actual compiler
error was fixed before continuing. No debug commands, admissions, new axioms,
target-assuming hypotheses, unsafe casts, disabled checks, changed PTS rules
or erased lambda annotations.

## Fresh compilation and public types

mktemp -d /tmp/pts-rk-material-graphs-fresh.XXXXXX allocated
/tmp/pts-rk-material-graphs-fresh.lVrxAm. Commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-graphs-fresh.lVrxAm --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-material-graphs-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories PTSrk -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-graphs-fresh.lVrxAm/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-graphs-2026-10-15/AUDIT.v > /tmp/pts-rk-material-graphs-types.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories PTSrk -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-graphs-fresh.lVrxAm/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-graphs-2026-10-15/AUDIT.v > /tmp/pts-rk-material-graphs-types-explicit.log 2>&1
```

Fresh model compilation exits 0 with 788 closed reports. Both explicit
type-audit commands exit 0 with 18 closed reports. The second makes even the embedding lemma's implicit
scope parameters explicit using Check @MG.graph_predicate_embeds; both raw
logs are preserved. AUDIT.v exposes the full implicit public types of all
16 new audited endpoints, the existing bounded selection laws and unchanged
original typing soundness, then prints their transitive assumptions. Original
soundness retains original RankSorts, Typing.typ, Preservation.wf and all
explicit supplied-model premises. A closed report does not discharge them.

## Recursive kernel checks

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories PTSrk -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialGraphs PTSrkModel.MaterialApplication PTSrkModel.ModelSoundness > /tmp/pts-rk-material-graphs-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-graphs-fresh.lVrxAm/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-graphs-core-kernel.log 2>&1
```

Both checks exit 0. Context inventories retain only the identical upstream
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep dependency.
No unsafe fixpoints, type-in-type or assumed positivity. Context inventories
and closed per-theorem Print Assumptions are distinct. Original core sources
match pristine upstream exactly.

## Complete local CI

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-graphs-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-graphs-ci.log 2>&1
```

Exit 0. Actionlint and all 202 stages pass, including pristine upstream
723cf2ec61c737ae82ba33d2e7db44f650122b0e and the two added stages
06zzbzk-material-graphs and 06zzbzl-material-application. No stage removed or
weakened; no hosted CI result claimed. Worktree CI can reuse caches; the
separate absolute-directory build supplies fresh compilation evidence.

## Integrity and continuation

```sh
git diff --exit-code -- 'theories/*.v' ':!theories/*/*.v' theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
git diff --exit-code 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
git diff --cached --stat
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
```

These pass; cached diff remains empty. Original core matches pristine upstream
exactly; original kernel/arithmetic/normalization/vendor sources are unchanged.
Scoped whitespace and new-file integrity scans pass. Source hashes above
identify the frozen proof versions submitted for fresh compilation.

Raw logs retain their original pts-rk-material-* basenames in this directory.
They are copied with cp -n, without overwriting earlier evidence. versions.log,
stages.tsv, upstream-commit.txt, 01-upstream.log, both new stage logs and
ci-result.txt come from the complete local CI diagnostic directory. Historical
paths inside all raw logs are left unchanged; no unrelated user logs or
generated compiler caches are included as new evidence.

Next goal: instantiate MaterialGraphs with the actual bounded selected
relation, deriving totality/uniqueness from MaterialBoundedSelection, and
compose MaterialApplication with the selector/fiber laws. Do not silently
identify application-based selection with the earlier union-valued predicate.
BoundedFormulaSelection.selection_certificate specifically uses value_bound c
(THREE unions of c), not merely the source relation's codomain Y. Internally
derive that bound from original ordered-pair witnesses and Union, then
instantiate application_value at that actual W; the graph specialization
at Y alone does not prove the old predicate's exact bridge. Prove the bounded
renaming identity for the actual selected predicate rather than assuming it.
Then instantiate actual denotation-family choice before internal validity,
soundness/normalization and cardinal/GCH/hierarchy bridges. Next baseline:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
