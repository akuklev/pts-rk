# Internal original context extension — 2026-10-15

Parent bbed0780ec37b314ff8073d659a2d3f798af8363. All existing dirty work,
intent-to-add files and unrelated logs preserved. Cached diff empty. No
staging, commit, push, lock deletion, toolchain installation or publish action.

## Exact boundary

MaterialContextScoping derives original context_rule extension and reuses
the parent's actual context_formula least certificate. The original context
constructor pairs parent context with declaration. Its context_termF is
preserved, not replaced by native syntax reconstruction. The valid-parent
version extracts the parent's bounds and scope from the actual validity
formula. extension_fields combines it with the checked valuation extension;
validity_extension_scoped uses the original validity constructor and no
longer assumes either child-scope certificate.

Declaration term scope, denotation, decoded membership and child/code bounds
remain explicit. Deriving declaration scope from the original typing formula
is the next internal bridge; its scope_guard occurs inside typing_cases.
This does not finish typed-family totality, material model soundness or
cardinal/GCH/hierarchy construction. No native agreement or soundness is
used as a material proof; no new axiom or unsafe check is added.

## Commands and observed results

Run from the repository root, with the pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
```

Baseline, exit 0 (cached):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-context-baseline.log 2>&1
```

Dune attempts 01, 02 and 08 use:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialContextScoping.vo > /tmp/pts-rk-material-context-08.log 2>&1
```

- 01: deliberately TERM-interrupted (timeout PID 10152), exit 130, to profile
  expensive context_shape conversion; not a compiler rejection or timeout.
- 02: exit 1, another Dune instance was still running. No lock removed.
- 08: exit 0, all six endpoints with six closed assumption reports.

Profile attempts 03–07 use this command with the corresponding log number:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/MaterialContextScoping.vo theories/ZFC_model/MaterialContextScoping.v > /tmp/pts-rk-material-context-07.log 2>&1
```

- 03: deliberately TERM-interrupted (timeout PID 10446), exit 143;
  context_shape tried converting the entire nested term-scope certificate.
- 04: exit 1, wrongly qualified rename_formula.
- 05: exit 1, dependent Fin casts required explicit eq_rect reduction.
- 06: deliberately TERM-interrupted (timeout PID 10884), exit 143; generic
  f_equal again attempted expanding the large certificate.
- 07: exit 0, four scope endpoints with four closed reports. Pointwise
  certificate-parameter rewriting avoids both expensive conversions without
  functional extensionality. The later two composition endpoints are checked
  by Dune attempt 08.

Fresh model build, exit 0, 857 closed reports; absolute directory allocated by mktemp:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-context-fresh.uSuVRI --display=short --no-buffer -j2 @theories/ZFC_model/audit > /tmp/pts-rk-material-context-fresh.log 2>&1
```

Full local CI, exit 0; actionlint and all 214 stages including pristine upstream:

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-context-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-context-ci.log 2>&1
```

Independent original-core kernel check and inventory comparison, both exit 0;
unchanged upstream functional_extensionality_dep only, no unsafe checks:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-context-core-kernel.log 2>&1
cmp /tmp/pts-rk-material-context-core-kernel.log docs/direct-r-handoff/verification/bzc-material-valuation-scoping-2026-10-15/pts-rk-material-scoping-core-kernel.log
```

Original kernel/arithmetic/normalization/vendor sources unchanged. Original
kernel sources match pristine upstream exactly. Shell syntax and scoped
diff whitespace checks pass. New-source scan finds no admissions, new axioms,
Abort, disabled checks or functional_extensionality.

Source SHA256: 5f7926a284ce89d882b056e314b12f298302d1b3e46ac585a0a6521428c5d984.

Original model recursive kernel check, exit 0, unchanged upstream context
dependency and no unsafe checks:

```sh
opam exec --switch=pts-rk-ci -- timeout 300 rocq check -silent -o -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories PTSrk -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories/ZFC_model PTSrkModel PTSrkModel.ModelSoundness > /tmp/pts-rk-material-context-model-kernel.log 2>&1
```

Public theorem types/definitions and transitive assumption reports (exit 0,
seven closed reports), followed by the new module's recursive kernel check
(exit 0, unchanged upstream functional_extensionality_dep only, no unsafe checks):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories PTSrk -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-context-fresh.uSuVRI/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-context-2026-10-15/AUDIT.v > /tmp/pts-rk-material-context-types.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 300 rocq check -silent -o -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories PTSrk -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-context-fresh.uSuVRI/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialContextScoping > /tmp/pts-rk-material-context-kernel.log 2>&1
```
