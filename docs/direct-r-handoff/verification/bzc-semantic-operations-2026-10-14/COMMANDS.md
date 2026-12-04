# Bounded semantic-operation checkpoint — 2026-10-14

Parent: bbed0780ec37b314ff8073d659a2d3f798af8363. All changes remain local
and uncommitted; no commit/push was requested for this continuation. Earlier
uncommitted closure/denotation work and the user's logs/ and .lia.cache are
preserved. The new BoundedSemanticOperations module certifies the SAME
original selected product code/bijection, lambda encoding and application.
It does not complete the bounded denotation operator or the material
BZC + injection-gap GCH + V_(omega+omega) interpretation.

## Toolchain and baseline

Run from the repository root with the installed pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-bounded-operations-baseline.log 2>&1
```

Exit 0 (cached, empty baseline.log); this is not fresh assumption evidence.
Versions: Rocq core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2,
Dune 3.23.1, opam 2.6.1. The complete installed inventory is in versions.log.

## Incremental compiler runs and elaboration diagnostics

Each numbered attempt used this command, with NN replaced by 01 through 15:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/BoundedSemanticOperations.vo > /tmp/pts-rk-bounded-operations-NN.log 2>&1
```

The raw outputs are retained as attempt-NN.log. No command timed out.

| Attempt | Exit | Result or first error |
| --- | --- | --- |
| 01 | 1 | Local Abbreviation with explicit parameters rejected; use Local Definition |
| 02 | 1 | Cannot infer the proposition hole in change |
| 03 | 0 | Selected pair/product-bundle certificate; three closed reports |
| 04 | 1 | Restriction correctness requires the explicit extended formula environment |
| 05 | 0 | Restriction/abstraction guards; five closed reports |
| 06 | 0 | General inverse/application guard; seven closed reports |
| 07 | 1 | Compiler explicitly terminated after stalling on global setoid_rewrite of lambda environment |
| 08 | 1 | Previous Dune instance still active; no proof compilation |
| 09 | 1 | Compiler explicitly terminated during final lambda witness inference/reduction |
| 10 | 1 | Previous Dune instance still active; no proof compilation |
| 11 | 1 | Compiler explicitly terminated during concrete Ens unfolding in final lambda witness |
| 12 | 1 | Selected projection made opaque before its deliberate unfolding in selected_pair |
| 13 | 1 | Extra closing parenthesis in application_certificate; lambda proof passed |
| 14 | 1 | Compiler explicitly terminated during concrete inverse unfolding in final application witness |
| 15 | 0 | Final product/lambda/application certificates; nine closed reports |

The four stalled attempts were investigated using a separate compiler with
timing enabled. Each used the following command with the directory/log pairs
listed below (the directory was allocated with mktemp -d):

```sh
opam exec --switch=pts-rk-ci -- timeout 60 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o PROFILE_DIR/BoundedSemanticOperations.vo theories/ZFC_model/BoundedSemanticOperations.v > PROFILE_LOG 2>&1
```

| Profile | PROFILE_DIR | PROFILE_LOG | Exit |
| --- | --- | --- | --- |
| 1 | /tmp/pts-rk-operations-profile.d03xba | /tmp/pts-rk-bounded-operations-profile.log | 143 |
| 2 | /tmp/pts-rk-operations-profile2.mNffUN | /tmp/pts-rk-bounded-operations-profile2.log | 143 |
| 3 | /tmp/pts-rk-operations-profile3.4RavNM | /tmp/pts-rk-bounded-operations-profile3.log | 143 |
| 4 | /tmp/pts-rk-operations-profile4.uzDxMw | /tmp/pts-rk-bounded-operations-profile4.log | 143 |

Raw outputs are profile.log and profile2.log through profile4.log. All four
profiles were explicitly terminated, not timed out or successfully checked.
After read-only process inspection, the own stalled compiler workers were
stopped using kill -TERM with PID pairs 88506/88714, 88884/89076,
89212/89264 and 89573/89687 respectively. All corresponding sessions closed.

The final fixes use explicit one-shot environment equalities and witnesses,
plus Local Opaque for selected projections and concrete Ens application,
inverse and dependent-product definitions AFTER selected_pair. This controls
elaboration only: no definition, theorem premise or kernel check is weakened.
No admission, axiom, unsafe flag or disabled checking was introduced.

## Fresh build, theorem types and transitive assumptions

mktemp -d /tmp/pts-rk-operations-fresh.XXXXXX allocated
/tmp/pts-rk-operations-fresh.iI9Ygy. The fresh build command was:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-operations-fresh.iI9Ygy --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-operations-fresh.log 2>&1
```

Exit 0, 553 closed source-level reports in fresh.log, including nine in
BoundedSemanticOperations. The following compiles the adjacent AUDIT.v
against these fresh objects rather than relying on cached Print output:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/vendor/zfc ZFC -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/theories PTSrk -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-operations-fresh.iI9Ygy/AUDIT.vo docs/direct-r-handoff/verification/bzc-semantic-operations-2026-10-14/AUDIT.v > /tmp/pts-rk-operations-types.log 2>&1
```

Exit 0. types.log records the full public theorem types and 12 closed
transitive Print Assumptions reports, including the original graph agreement
and model soundness theorems. Explicit model and rank/family-bound premises
are retained in the new operation theorems; they are not erased by a closed
assumption report. Application correctness has NO membership premise on its
function/argument inputs. The lambda formula certifies restriction of the
body graph to its actual domain and quantifies the original selected
bijection internally. No complete material BZC theorem is claimed.

## Recursive kernel checks and upstream comparison

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/vendor/zfc ZFC -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/theories PTSrk -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/theories/ZFC_model PTSrkModel PTSrkModel.BoundedSemanticOperations PTSrkModel.ModelSoundness > /tmp/pts-rk-operations-kernel.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-operations-fresh.iI9Ygy/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-operations-core-kernel.log 2>&1
```

Both exit 0. kernel.log and core-kernel.log report the identical upstream
context-level functional_extensionality_dep dependency; no unsafe fixpoints,
type-in-type or assumed positivity. The closed public-theorem reports and
this wider library-context dependency are different evidence, both retained.

## Complete local CI and source-integrity checks

```sh
export DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-semantic-operations-2026-10-14"
bash tools/check-local-ci.sh > /tmp/pts-rk-operations-ci.log 2>&1
```

Exit 0; actionlint and all 177 staged builds pass, including pristine
upstream and the added 06zzbw-bounded-semantic-operations stage. No previous
stage was removed. ci.log, stages.tsv, ci-result.txt and versions.log retain
the results; individual stage logs remain in DIRECT_R_LOG_DIR. This is local
verification, not a hosted CI run. The long-running fresh and CI sessions
were already finished when polled after the user interrupted the wait.

```sh
git diff --exit-code -- theories/*.v theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
bash -n tools/ci-check-direct-r.sh tools/check-local-ci.sh
git diff --check -- '*.v' '*.md' '**/dune' '*.sh'
```

These checks pass. Unfiltered diff --check flags trailing spaces in preserved
raw compiler output from earlier checkpoints; those logs are not reformatted.
The new module is included in Dune's audit alias and staged CI. Generated
build objects, caches and unrelated user logs were not added to this evidence
directory, staged, or committed.

Next exact baseline command is the targeted audit in the first code block.
The next proof obligation is the full positive denotation rule operator:
certify original syntax/context/lookup/typing guards, compose the checked
family/operation guards, and prove least-closure agreement for original
typed valid valuations. Material cardinal/GCH/hierarchy bridges and internal
soundness translation remain open afterward.
