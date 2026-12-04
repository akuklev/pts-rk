# Internal sort totality and graph collection — 20 October 2026

Checkout `/Users/akuklev/air/pts-rk`, branch `main`, initial HEAD
`ffa7131be99bcbef3f1a787fce23126c3d310811`. Existing dirty work, including
concurrent self-interpreter updates, is preserved. This task performs no
staging, commit, push, merge or public PR update. The reference ZFC_model
is checked against that frozen PR #1 revision.

## Proof boundary

- MaterialSortDenotation proves the literal original sort certificate's
  bounded totality from singleton closure and numeral-tripling totality,
  including an empty set-axiom theory specialization. Its uniqueness
  theorem uses numeral-function uniqueness and Extensionality, not Choice.
  typed_sort_denotation_exists constructs an original denotation value
  from original typing/validity, a sort constructor, and explicit numeral
  and envelope laws. No value or denotation leaf is supplied.
- MaterialSortGraph constructs both the exact domain of sort codes in H
  and their bounded functional value graph. Relation totality/uniqueness
  are proved before graph collection; the application law returns the
  original certificate. No sort table or arbitrary selector is assumed.

No native semantic agreement/soundness supplies a material proof here.
The empty-theory result has explicit closure/numeral premises. Other
endpoints have derives BZC signatures; a source-call audit does not change
that signature to BZ. General denotation coherence, the numeral/global-data
laws, variable lookup, membership, binder cases and the whole-model BZC
reduction remain open. The whole model still uses Choice.

## Environment

```sh
export PATH=/Users/akuklev/.local/share/pts-rk-ci/bin:$PATH
export OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam
export OPAMSWITCH=pts-rk-ci
```

Existing pinned Rocq 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2 and Dune 3.23.1. No installation. version.log records Rocq;
the complete pinned inventory is in the preceding separation audit.

## Baseline and development

The initial incremental baseline command exited 0 with empty output
(cached success, not a fresh assumptions run):

```sh
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-leaves-choice.27UiOL @theories/BZC_model/audit
```

All development builds used that absolute directory. The exact command
for each row is `opam exec -- dune build
--build-dir=/tmp/pts-rk-bzc-leaves-choice.27UiOL TARGET`. Combined output
was retained in the named log: attempts 01–02 used `2>&1 | tee` with
`set -o pipefail`; attempts 03–07 used `> LOG 2>&1`, saved `$?`, printed
the final log lines, and returned the saved status.

| Log | Target | Exit/result |
|---|---|---|
| build-01.log | theories/BZC_model/MaterialSortDenotation.vo | 0, certificate totality |
| build-02.log | theories/BZC_model/MaterialSortDenotation.vo | 1, assertions were sequenced across multiple proof goals |
| build-03.log | theories/BZC_model/MaterialSortDenotation.vo | 1, missing closing parenthesis in typed-existence statement |
| build-04.log | theories/BZC_model/MaterialSortDenotation.vo | 0, totality, uniqueness and typed denotation existence |
| build-05.log | theories/BZC_model/MaterialSortGraph.vo | 1, parameter map not inferred in uniqueness application |
| build-06.log | theories/BZC_model/MaterialSortGraph.vo | 0, domain existence and functional graph |
| build-07.log | theories/BZC_model/MaterialSortGraph.vo | 0, combined domain/graph construction and application law |

No timeout or interruption occurred. Fixes change proof sequencing,
syntax and explicit parameter instantiation, not the material formulas.

## Fresh verification

The fresh build directory `/tmp/pts-rk-bzc-sort.RTSnx1` was allocated with
`mktemp -d /tmp/pts-rk-bzc-sort.XXXXXX`. Run from the repository root:

```sh
bash docs/direct-r-handoff/verification/bzc-sort-totality-2026-10-20/RUN.sh
```

RUN.sh records each exact expanded command, combined output and exit code.
Its fresh-build command is:

```sh
opam exec -- dune build -j 2 --build-dir=/tmp/pts-rk-bzc-sort.RTSnx1 \
  @theories/ZFC_model/audit @theories/BZC_model/audit
```

AUDIT.v checks ten public types and prints their transitive assumptions,
including unchanged original_typing_sound and the prior Choice strength
test. Recursive rocq check covers the core, original model and both new
modules. The independent core check is compared to the pre-edit baseline.
The script also checks CI shell syntax, the frozen ZFC diff, and hashes
the new source/build files.

Every recorded RUN.sh stage completed with exit 0:

- fresh-build.log: 890 closed source-level assumption reports;
- public-types.log: ten public types and ten closed assumption reports;
- kernel.log: recursive checking succeeds, with only unchanged upstream
  functional_extensionality_dep, no type-in-type, unsafe (co)fixpoints or
  assumed positivity;
- core-comparison.log: core assumption inventory is byte-identical to the
  pre-edit baseline;
- ci-shell.log and frozen-zfc.log: shell syntax and frozen reference checks
  pass;
- source-sha256.log: hashes of the new proof modules and build/CI files.

Static checks also pass (exit 0; static.log and static-exit-code.txt):

```sh
bash docs/direct-r-handoff/verification/bzc-sort-totality-2026-10-20/STATIC.sh \
  > docs/direct-r-handoff/verification/bzc-sort-totality-2026-10-20/static.log 2>&1
```

STATIC.sh contains the exact scoped whitespace scan, staged-target coverage
check (all 50 BZC modules), and admission/axiom/unsafe-flag source scan of
the two new modules. These scans supplement, not replace, kernel checking.

Replaying RUN.sh with the same directory may reuse cached compilation;
allocate a new absolute directory for another fresh source-assumption run.

No complete staged CI run, remote CI success, whole-model soundness or
Choice elimination is claimed.

## Exact next proof goal

Derive singleton closure and the total/unique laws of the ORIGINAL
BoundedCodeArithmetic.numeral_tripling_graph from its bounded iteration
certificate internally. Do not replace that graph by a supplied native
table or use native agreement. Then continue variable lookup and the
original typing/validity induction for semantic membership and binder
family totality; finally derive the cardinal/GCH/hierarchy bridges.

Next build command in the pinned environment:

```sh
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-sort.RTSnx1 \
  theories/BZC_model/MaterialSortGraph.vo
```
