# Internal denotation leaves and Choice audit — 20 October 2026

Checkout `/Users/akuklev/air/pts-rk`, branch `main`, HEAD
`ffa7131be99bcbef3f1a787fce23126c3d310811`. All existing dirty changes are
preserved. No commit, push, merge or PR update requested/performed.
`theories/ZFC_model` remains identical to that PR #1 revision.

## Proof boundary

Three new modules in library PTSrkBZCModel:

- MaterialTuples: the original bounded tuple formula has internal witnesses
  from an empty element of H, pair closure of H and the field bounds. The
  theorem is parametric in the material theory; an explicit corollary uses
  the empty set-axiom theory.
- MaterialDenotationConstructors: internal original leaf-denotation
  constructors, original typing/validity input guards, and judgment-node
  existence. The least relation and node are constructed. The final theorem
  retains Power H, empty-element/pair-closure/omega-in-H guards, a semantic
  value bound and the literal sort/variable certificate. It does not prove
  those leaf certificates total, semantic membership, the binder cases,
  cardinal bridges, or the whole BZC model reduction.
- ChoiceAudit: Ens-level equivalence of unrestricted subset selectors with
  family_choice, without assuming Choice. It is neither a material BZ proof
  nor a proof that every restricted PTS model requires full Choice.

The source/call audit is in theories/BZC_model/CHOICE_AUDIT.md. No native
soundness/agreement theorem supplies any new material deduction. No new
axioms, admissions, unsafe checking flags, or PTS-rule changes.

## Environment

```sh
export PATH=/Users/akuklev/.local/share/pts-rk-ci/bin:$PATH
export OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam
export OPAMSWITCH=pts-rk-ci
```

Existing pinned Rocq 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2 and Dune 3.23.1. No installation. See version.log and the
preceding bzc-separation-2026-10-20/versions.log for the complete inventory.

## Baseline and development attempts

Initial incremental baseline, exit 0 with empty output (cached success,
not a fresh Print Assumptions run):

```sh
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-split.VAAGHc @theories/BZC_model/audit
```

Development builds use this same absolute directory. For each row, the
exact command is `opam exec -- dune build
--build-dir=/tmp/pts-rk-bzc-split.VAAGHc TARGETS`; combined stdout/stderr was
retained with `2>&1 | tee build-NN.log` under shell `set -o pipefail`.

| Log | Targets (relative to repository root) | Exit/result |
|---|---|---|
| build-01.log | theories/BZC_model/MaterialDenotationConstructors.vo | 130, deliberately interrupted expensive formula elaboration |
| build-02.log | theories/BZC_model/MaterialDenotationConstructors.vo | 1, first actual compiler error: unresolved Formula placeholder |
| build-03.log | theories/BZC_model/MaterialDenotationConstructors.vo | 1, unresolved context-list placeholder |
| build-04.log | theories/BZC_model/MaterialDenotationConstructors.vo theories/BZC_model/ChoiceAudit.vo | 0, initial leaf constructors and Choice equivalence |
| build-05.log | theories/BZC_model/MaterialDenotationConstructors.vo | 0, typed/valid guards and leaf constructor |
| build-06.log | theories/BZC_model/MaterialTuples.vo | 0, generic tuples, first attempt |
| build-07.log | @theories/BZC_model/audit | 1, unnecessary renaming rewrite found no matching subterm |
| build-08.log | @theories/BZC_model/audit | 1, deliberately interrupted expensive final proof elaboration |
| build-09.log | @theories/BZC_model/audit | 1, deliberately interrupted same elaboration; diagnosis required an explicit finite-parameter renaming lemma |
| build-10.log | @theories/BZC_model/audit | 0, final incremental audit; seven new leaf-module closed reports |

The timed diagnostic diagnostic-01.log pinpointed expansion of the literal
least-certificate formula. It was deliberately interrupted (exit 1), not
a successful build or a timeout. It used:

```sh
opam exec -- rocq c -time \
  -Q /tmp/pts-rk-bzc-split.VAAGHc/default/vendor/zfc ZFC \
  -Q /tmp/pts-rk-bzc-split.VAAGHc/default/theories PTSrk \
  -Q /tmp/pts-rk-bzc-split.VAAGHc/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity \
  -Q /tmp/pts-rk-bzc-split.VAAGHc/default/theories/ZFC_model PTSrkModel \
  -Q /tmp/pts-rk-bzc-split.VAAGHc/default/theories/BZC_model PTSrkBZCModel \
  /tmp/pts-rk-bzc-split.VAAGHc/default/theories/BZC_model/MaterialDenotationConstructors.v
```

Fixes preserve formulas: keep certificates folded during renaming, name
the exact target/context instead of unconstrained placeholders, and prove
pointwise renaming of the finite model-parameter map explicitly. No
functional-extensionality axiom was added for parameter maps.

## Fresh verification

Run from the repository root:

```sh
bash docs/direct-r-handoff/verification/bzc-denotation-leaves-choice-2026-10-20/RUN.sh
```

RUN.sh records exact expanded commands, complete output and exit codes
for each stage. Its first recorded run uses a new absolute directory allocated by mktemp:
`/tmp/pts-rk-bzc-leaves-choice.27UiOL`. The build command is:

```sh
opam exec -- dune build -j 2 --build-dir=/tmp/pts-rk-bzc-leaves-choice.27UiOL \
  @theories/ZFC_model/audit @theories/BZC_model/audit
```

AUDIT.v checks eight public types and prints their transitive assumptions,
including unchanged original_typing_sound. The separate recursive kernel
check covers the core, reference model, and new leaf/Choice endpoints (and
their dependencies). A separate core check compares its inventory with the
preceding pre-edit baseline. The script also checks the CI driver's syntax
and the frozen reference diff. All stages completed with exit 0:

- fresh-build.log: **880** closed source-level assumption reports;
- public-types.log: eight public types and **eight** closed assumption reports;
- kernel.log: recursive checking succeeds; only the unchanged upstream
  functional_extensionality_dep appears, with no type-in-type, unsafe
  (co)fixpoints or assumed positivity;
- core-comparison.log: the independent core context inventory compares
  byte-identically to the preceding pre-edit baseline;
- ci-shell.log and frozen-zfc.log: shell syntax and the frozen reference
  diff both pass.

Replaying RUN.sh unchanged may reuse cached compilation; allocate another
fresh absolute build directory for a future fresh source-assumption run.
The separate AUDIT.v invocation always prints its selected assumptions.

Source hashes are in source-sha256.txt. No full staged local CI driver or
remote CI run is claimed. No generated proof object is committed.

## Next proof step

Derive the literal leaf certificates and semantic value bounds internally
from the original sort/variable typing cases and the hierarchy's actual
numeral, decoder and lookup graphs. Continue binder-family totality and
semantic membership, without using native agreement as a material proof.
Then derive the cardinal/GCH/hierarchy bridges. Choice elimination, if
possible, needs an independent internal uniqueness/totality argument;
native coherence already uses the current Choice-based proof.

Next command in the pinned environment:

```sh
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-leaves-choice.27UiOL \
  theories/BZC_model/MaterialDenotationConstructors.vo
```
