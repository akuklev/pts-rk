# Internal material least closure — 2026-10-15

Parent bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding dirty work,
intent-to-add files, unrelated logs/ and .lia.cache preserved. Cached diff
empty. No staging, commit, push, installation or external write requested
or performed in this checkpoint.

## Exact proof boundary

The next denotation-family totality/validity step needs least-closure
induction INSIDE the original material proof system. BoundedClosure's
existing semantic closure laws do not supply MaterialSetTheory.derives.

MaterialClosure translates the EXISTING positive Rule syntax and its literal
rule_formula, not a different operator. Structural induction constructs
actual original material deduction terms for monotonicity, including bounded
universal and existential rule premises. Power Set and bounded Separation
then give least-set existence, bounds, minimality, closedness, one-step-image
existence and the exact fixed-point law. Monotonicity and the fixed point are
derived, not assumptions. The least predicate is a literal renamed instance
of the EXISTING BoundedClosure.least_formula.

MaterialClosureInduction constructs the exact subset defined by a
syntactically bounded property q. Its invariantF says that this exact subset
is operator-closed; it does NOT mention the least relation D or assume the
desired property on D. Minimality yields the bounded induction principle.
In applications this subset-closedness MUST STILL BE DERIVED; the generic
theorem does not establish particular validity or soundness invariants.
Arbitrary native Prop predicates are not admitted as bounded atoms.

MaterialModelClosure proves an INTERNAL equivalence with the LITERAL
BoundedWeakening.least_setF used by the original final formulas. It derives
the certificate's closedness, fixed point and bounded induction laws, and
constructs actual witnesses in Q = Power J. Specialization gives witness
existence and fixed-point laws for the EXISTING denotation relation_certificate
and validity certificate, inside Power H. No closure table is supplied as
a premise. The Power Set characterization is an explicit formula premise.

Representative final types (full exact public types in the retained type log):

```coq
rule_monotone {k} (p : BC.Rule k) :
  forall n (f : Fin k -> Fin n) (R T : Fin n),
  derives BZC n nil
    (impl (subsetF R T) (impl (ruleF p f R) (ruleF p f T))).

least_fixed_point k n p (f : Fin k -> Fin n) (J Q D : Fin n) :
  derives BZC n nil
    (impl (powerF Q J) (impl (leastF p f J Q D) (advanceF p f J D D))).

certificate_induction k n p (f : Fin k -> Fin n) (J Q D : Fin n) q :
  derives BZC n nil (impl (powerF Q J)
    (impl (embed_bounded (BW.least_setF p f J Q D))
      (impl (MI.invariantF p f J q) (MI.propertyF q D)))).

certificate_exists k n p (f : Fin k -> Fin n) (J Q : Fin n) :
  derives BZC n nil (impl (powerF Q J)
    (ex (conj (member fzero (fsucc Q))
      (conj (embed_bounded
        (BW.least_setF p (fun i => fsucc (f i)) (fsucc J) (fsucc Q) fzero))
        (advanceF p (fun i => fsucc (f i)) (fsucc J) fzero fzero))))).
```

These are actual derives BZC proofs, not native satisfaction/agreement or
semantic completeness. No Choice, GCH, supplied hierarchy, Replacement,
new axiom, admission, target assumption, altered PTS rule, erased annotation,
unsafe cast or disabled check is introduced by these closure deductions.
They are NOT a completed model reduction. The model-specific bounded
invariants and actual denotation-family source totality/validity transport
remain open, followed by internal original soundness/normalization and
cardinal/comparison/GCH/hierarchy bridges. Existing native soundness remains
parameterized; its closed report does not discharge its explicit premises.
No bare-BZC promotion is claimed.

## Frozen sources

| Source | Lines | SHA-256 |
| --- | --- | --- |
| MaterialClosure.v | 387 | dd0497a0ddccf5dde522c4e295c12247a9561b183ed72227926840d6bb40756e |
| MaterialClosureInduction.v | 93 | 3b0af308c17a8ddfcaaf1fd952bc3e949e25c56535bc31575f0e2d85de95feb8 |
| MaterialModelClosure.v | 170 | 49cd7bf8d2fa92ded15ff186f26aefed015c38e52d2ef44ce9b76c9aa937caa4 |

All commands run from the repository root in the existing pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- rocq -v
opam exec --switch=pts-rk-ci -- dune --version
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-family-baseline.log 2>&1
```

Baseline exits 0, cached. Rocq core 9.2.0, Stdlib 9.1.0,
Equations 1.3.2+9.2, OCaml 4.14.2, Dune 3.23.1, opam 2.6.1.
Complete toolchain inventory retained in versions.log.

## Incremental compiler evidence

NN denotes the two-digit attempt number, including successful intermediate
milestones. Raw logs retain the first real error, fixed before proceeding.

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialClosure.vo > /tmp/pts-rk-material-closure-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialClosureInduction.vo > /tmp/pts-rk-material-closure-induction-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialModelClosure.vo > /tmp/pts-rk-material-model-closure-NN.log 2>&1
```

| Module / attempt | Exit | First compiler error or verified milestone |
| --- | --- | --- |
| Closure 01 | 1 | ruleF expansion prevented matching the inductive renaming lemma |
| Closure 02 | 1 | fold ruleF could not infer its scope |
| Closure 03 | 1 | change could not infer the proof-context placeholder |
| Closure 04 | 0 | Internal positive-rule monotonicity; one closed report |
| Closure 05 | 1 | closed_rename needed explicit ruleF folding |
| Closure 06 | 1 | Normalized parameter map no longer matched the proposed rewrite |
| Closure 07 | 1 | Least-predicate embedding needed explicit closedF folding |
| Closure 08 | 1 | Redundant rule_rename in least_closed |
| Closure 09 | 1 | Shifted rule premise needed its input-map equality |
| Closure 10 | 0 | Least-set existence, bound, minimality and closedness; five reports |
| Closure 11 | 1 | advance_rename needed an explicit enclosing formula map |
| Closure 12 | 1 | Redundant embedding rewrite in bounded Separation instance |
| Closure 13 | 1 | Formula shape needed explicit normalization before map rewrite |
| Closure 14 | 1 | Extra conjunction projection before advance_member |
| Closure 15 | 0 | Exact one-step-image/fixed-point laws; ten closed reports |
| Induction 01 | 0 | Bounded subset-invariant induction; three closed reports |
| Model closure 01 | 1 | Shifted certificate parameter map needed normalization |
| Model closure 02 | 1 | Specialized iff needed unfolding before least_test_rename |
| Model closure 03 | 1 | iffF remained opaque under material rename |
| Model closure 04 | 0 | Literal certificate and actual denotation/validity fixed points; five reports |
| Model closure 05 | 1 | Redundant bounded_least_rename after existential reduction |
| Model closure 06 | 0 | Internal induction and actual relation witnesses in Power H; nine reports |

No timeout or interruption in these compiler attempts. Temporary diagnostics
removed; no proof admission or bypass.

## Fresh compilation and public types

mktemp -d /tmp/pts-rk-material-model-closure-fresh.XXXXXX allocated
/tmp/pts-rk-material-model-closure-fresh.ZGLmYC.

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-model-closure-fresh.ZGLmYC --display=short --no-buffer -j2 @theories/ZFC_model/audit > /tmp/pts-rk-material-model-closure-fresh.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/theories PTSrk -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-model-closure-2026-10-15/AUDIT.v > /tmp/pts-rk-material-model-closure-types.log 2>&1
```

AUDIT.v prints all 22 new public endpoints, rule/least/fixed-point and
invariant/property definitions, earlier bounded formula choice, and unchanged
native original typing soundness. Each endpoint's transitive assumptions is
reported separately. Fresh model compilation exits 0 with 827 closed reports;
the explicit public-type audit exits 0 with 24 closed transitive reports.

## Recursive checks and full local CI

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/theories PTSrk -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialClosure PTSrkModel.MaterialClosureInduction PTSrkModel.MaterialModelClosure PTSrkModel.ModelSoundness > /tmp/pts-rk-material-model-closure-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-model-closure-fresh.ZGLmYC/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-model-closure-core-kernel.log 2>&1
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-model-closure-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-model-closure-ci.log 2>&1
git diff --exit-code -- 'theories/*.v' ':!theories/*/*.v' theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
git diff --exit-code 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
git diff --cached --stat
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- AGENTS.md docs/DirectR-CI.md docs/direct-r-handoff/DECISIONS.md docs/direct-r-handoff/STATE.md theories/ZFC_model tools/ci-check-direct-r.sh
```

Actionlint and all 208 local CI stages pass (exit 0), including pristine
upstream and the three added 06zzbzp/q/r stages. None removed or weakened;
no hosted CI result claimed. Shell syntax and scoped whitespace checks pass.
Original kernel/arithmetic/normalization/vendor sources unchanged. The
original core matches pristine upstream exactly. Raw source checks find no
admissions, new axioms or disabled checks in these new modules. Cached diff
empty. No staging, commit or push.

Both recursive kernel checks exit 0. The model-context inventory contains
only the unchanged upstream functional_extensionality_dep, with no unsafe
fixpoints, type-in-type or assumed positivity. The independent original
Ranks inventory is byte-identical to the preceding checkpoint, verified by:

```sh
cmp /tmp/pts-rk-material-model-closure-core-kernel.log docs/direct-r-handoff/verification/bzc-material-selected-graphs-2026-10-15/pts-rk-material-selected-graphs-core-kernel.log
```

This imported-context inventory is distinct from the closed per-theorem
Print Assumptions reports. No timeout or interruption in this checkpoint.

Raw logs are copied with cp -n, preserving basenames and not overwriting
historical evidence. No unrelated user logs or generated caches included.
Next baseline command in the pinned environment:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit
```
