# Internal valuation-scope extension — 2026-10-15

Parent bbed0780ec37b314ff8073d659a2d3f798af8363. Existing dirty work preserved;
cached diff empty. No staging, commit, push or installation performed.

Four endpoints derive the original valuation-rule extension, least-certificate
extension, literal original scope extension, and scope extension with parent
bounds/scope extracted from original validity. They are deductions in the
independent material BZC calculus. Power H, child ambient bounds, the original
singleton/pair shapes and the new pair code's membership in H remain explicit.
No native reconstruction or ambient soundness is used. This is not whole-model
BZC soundness, typed-family totality, or a hierarchy/cardinal bridge.

## Commands

Run at the repository root, using the pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
```

Baseline (cached), exit 0:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-scoping-baseline.log 2>&1
```

Attempts 01–08 use timeout 120; 09–10 use timeout 180:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialValuationScoping.vo > /tmp/pts-rk-material-scoping-10.log 2>&1
```

- 01: compiler error, unresolved context placeholder.
- 02–03: compiler error, renamed-rule rewrite after ruleF unfolded.
- 04–07: compiler error, existential rule constructor inference.
- 08: exit 0, two generic endpoints and two closed reports.
- 09: exit 1, final bridge parameter-map inference, after two closed reports.
- 10: exit 0, all four endpoints and four closed reports.

An attempted TERM of the attempt-05 timeout PID found no such process:
the build had already ended with a compiler error. No build was interrupted.

Fresh model audit, exit 0, 851 closed reports (absolute directory allocated by mktemp):

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz --display=short --no-buffer -j2 @theories/ZFC_model/audit > /tmp/pts-rk-material-scoping-fresh.log 2>&1
```

Complete local CI, exit 0, actionlint and 213 stages including pristine upstream:

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-valuation-scoping-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-scoping-ci.log 2>&1
```

Independent original-core recursive kernel check and bytewise comparison,
both exit 0:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-scoping-core-kernel.log 2>&1
cmp /tmp/pts-rk-material-scoping-core-kernel.log docs/direct-r-handoff/verification/bzc-material-family-instance-2026-10-15/pts-rk-material-family-instance-core-kernel.log
```

Original core sources match pristine upstream exactly. Arithmetic,
normalization and vendor sources are unchanged. Shell syntax checks pass;
no admissions, axioms, Abort, disabled checks or functional extensionality
appear in the new source. The unchanged core inventory contains only the
upstream functional_extensionality_dep dependency and no unsafe checks.

Original model recursive kernel check against fresh artifacts, exit 0;
only unchanged upstream functional_extensionality_dep, no unsafe checks:

```sh
opam exec --switch=pts-rk-ci -- timeout 300 rocq check -silent -o -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories PTSrk -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories/ZFC_model PTSrkModel PTSrkModel.ModelSoundness > /tmp/pts-rk-material-scoping-model-kernel.log 2>&1
```

Source SHA256: 5d0b05eee6e95d0929db9eac2173006183fade6e1c426071b220d9ed864dafe6.

Exact public theorem types/definitions and assumption reports (exit 0, five
closed reports), and recursive kernel check of the new module (exit 0,
unchanged upstream functional_extensionality_dep only; no unsafe checks):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories PTSrk -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-valuation-scoping-2026-10-15/AUDIT.v > /tmp/pts-rk-material-scoping-types.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 300 rocq check -silent -o -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories PTSrk -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-valuation-scoping-fresh.DL1BOz/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialValuationScoping > /tmp/pts-rk-material-scoping-kernel.log 2>&1
```
