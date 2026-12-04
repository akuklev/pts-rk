# Internal denotation-family instantiation — 2026-10-15

Parent bbed0780ec37b314ff8073d659a2d3f798af8363. All preceding dirty work,
intent-to-add files, unrelated logs and .lia.cache preserved. Cached diff
empty. No staging, commit, push or installation requested or performed.

## Exact boundary

MaterialDenotationFamily uses the LITERAL existing
BoundedDenotationChoice.family_formula. It proves, in the original independent
material calculus, equality substitution in denotation's valuation field,
family/denotation equivalence at the actual original ordered-pair extension,
bounded-choice instantiation, selected graph lookup denotation, and inhabited
selected denotation for every domain member. Pair uniqueness, not native
Ens agreement, identifies the existential valuation in the family predicate
with the supplied original extension code.

denotation_family_choice constructs a function graph satisfying the literal
family predicate. Its object-language totalF premise is precisely totality
of that source formula over X with witnesses in Y. This premise is STILL
UNPROVED for arbitrary typed valid inputs. The theorem does not assume the
target soundness theorem, but neither does this generic-choice specialization
establish it. chosen_family_inhabited derives an actual y in Y with graph
application and denotation at the original extended valuation; it assumes
the selected graph laws, domain membership, and the actual pair shape.

No native soundness/agreement theorem, new axiom, operation/denotation table,
GCH, hierarchy, or unbounded Separation is used as a material proof.
The internal choice instance uses the existing material BZC Choice axiom.
Internal typed-family totality, validity transport, original soundness/
normalization, and material cardinal/GCH/hierarchy bridges remain open.

## Toolchain and incremental commands

All commands run at the repository root with:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
```

Pinned versions: Rocq core/runtime 9.2.0, Stdlib 9.1.0,
Equations 1.3.2+9.2, OCaml 4.14.2, Dune 3.23.1, opam 2.6.1.
Full resolved inventory is retained by local CI.

Cached baseline, exit 0:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-family-instance-baseline.log 2>&1
```

Dune attempts 01–06 and 10 use:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialDenotationFamily.vo > /tmp/pts-rk-material-family-instance-NN.log 2>&1
```

- 01 exit 1: missing imported couple_rename.
- 02 exit 0: first three endpoints, three closed reports.
- 03 exit 1: composed parameter map did not match generic rewrite.
- 04 exit 0: choice and lookup endpoints, five closed reports.
- 05 exit 1: extra closing parenthesis in inhabited-witness theorem type.
- 06 explicitly SIGTERM-interrupted after profiling (compiler PID 99575),
  Dune exit 1. This is not a type rejection or an elapsed timeout.
- 10 exit 0: final six closed reports.

Manual profile attempts 07–09 use:

```sh
opam exec --switch=pts-rk-ci -- timeout 90 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/MaterialDenotationFamily.vo theories/ZFC_model/MaterialDenotationFamily.v > /tmp/pts-rk-material-family-instance-NN.log 2>&1
```

07/08 explicitly SIGTERM-interrupted (compiler PIDs 99675/99918), exit 143.
Exact diagnostic termination commands: `kill -TERM 99575 99675` and
`kill -TERM 99918`, after read-only process inspection identified these
own compilation processes.
09 exits 0 with all six reports. Profiling isolated the final inhabited
witness proof: normalizing BOTH nested denotation renamings avoids enormous
definitional conversion. Positional premise receipts are retained too.
No timeout limit was reached and no Show/Abort/admission was introduced.
Manual basename-mask/loadpath warnings are preserved; final Dune compilation
uses the proper PTSrkModel binding.

## Fresh checks

Fresh absolute directory allocated by
`mktemp -d /tmp/pts-rk-material-family-instance-fresh.XXXXXX`:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-family-instance-fresh.sSTfrE --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-material-family-instance-fresh.log 2>&1
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-family-instance-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-family-instance-ci.log 2>&1
```

CI exits 0: actionlint and all 212 stages pass (213 TSV lines including the
header), including pristine upstream. New stage: 06zzbzv-material-denotation-family.
Fresh compilation exits 0 with 847 closed source-level reports. Final
type/kernel checks also exit 0, as detailed below.
No stages removed or weakened; no hosted CI result is claimed.

Final fresh public-type and recursive model-kernel commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/theories PTSrk -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-family-instance-fresh.sSTfrE/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-family-instance-2026-10-15/AUDIT.v > /tmp/pts-rk-material-family-instance-types.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 300 rocq check -silent -o -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/theories PTSrk -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialDenotationFamily PTSrkModel.ModelSoundness > /tmp/pts-rk-material-family-instance-kernel.log 2>&1
```

Public-type audit exits 0 with eight closed transitive reports: six new
endpoints, prior bounded formula choice and unchanged native original typing
soundness. It prints the actual family_formula, parameter mapping, totalF,
chosenF, generic totality and selected function laws, so the remaining
totality premise is explicit. Recursive model-kernel check exits 0; its
context contains only the unchanged upstream functional_extensionality_dep,
with no type-in-type, unsafe fixpoints or assumed positivity. These context
assumptions are distinct from the closed transitive endpoint reports.

## Source and integrity

MaterialDenotationFamily.v: 197 lines, SHA256
f00dd23e52a695d3c7ea1c6858456b5419fb773cca3af3b1f258f9cee4fbef86.

The following checks exit 0; cached diff remains empty:

```sh
git diff --exit-code -- 'theories/*.v' ':!theories/*/*.v' theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
git diff --exit-code 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
git diff --cached --stat
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
```

Original kernel/arithmetic/normalization/vendor sources are unchanged;
the original kernel matches pristine upstream exactly.

Independent original-core kernel check and inventory comparison, both exit 0:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-family-instance-fresh.sSTfrE/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-family-instance-core-kernel.log 2>&1
cmp /tmp/pts-rk-material-family-instance-core-kernel.log docs/direct-r-handoff/verification/bzc-material-validity-2026-10-15/pts-rk-material-validity-core-kernel.log
```

The context inventory is byte-identical to the preceding checkpoint: only
upstream functional_extensionality_dep, no type-in-type, unsafe fixpoints
or assumed positivity. Scoped git diff --check and the new-source scan pass;
no admissions, axioms, Abort, disabled checks or trailing whitespace found.
