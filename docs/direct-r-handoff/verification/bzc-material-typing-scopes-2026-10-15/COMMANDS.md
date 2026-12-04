# Internal original typing scopes — 2026-10-15

Parent bbed0780ec37b314ff8073d659a2d3f798af8363. Existing dirty work,
intent-to-add files, unrelated logs and caches preserved. Cached diff empty.
No staging, commit, push, installation, lock removal or publication performed.

## Exact boundary

MaterialTypingScopes proves original quadruple and five-field typing-node
injectivity in the independent material BZC calculus. It extracts the actual
typing rule's scope_guard and transports context/term/type scopes to the
supplied fields using material equality substitution. typing_scopes derives
these guards from the FINAL original typing_formula via its actual least
certificate and fixed-point law. original_typing_scopes exposes the literal
uninstantiated source formula. typed_declaration_scope and
validity_extension_typed compose this with the preceding validity constructor.

Neither declaration scope nor either child scope is a separate premise of
validity_extension_typed. Original typing and parent validity are premises,
as are original declaration denotation, decoded membership, child/code bounds
and the relevant Power H certificate. No target model-soundness hypothesis,
native reconstruction/typing agreement, GCH strengthening, new axiom or unsafe
check is introduced. Typed-family totality, full internal soundness/
normalization and material hierarchy/cardinal bridges remain open.

## Exact commands and results

At repository root, using the pinned environment:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
```

Baseline, exit 0 (cached):

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-typing-scopes-baseline.log 2>&1
```

Dune attempts 01, 05 and 06 use the respective log number:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialTypingScopes.vo > /tmp/pts-rk-material-typing-scopes-06.log 2>&1
```

- 01: exit 0, original quad/typing-node injectivity, two closed reports.
- 05: exit 1 after five closed reports: cannot infer the context placeholder
  in typed_declaration_scope. Replaced it by explicit goal-context capture.
- 06: exit 0, all seven endpoints and seven closed reports.

Profile attempts 02–04 use the respective log number:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/MaterialTypingScopes.vo theories/ZFC_model/MaterialTypingScopes.v > /tmp/pts-rk-material-typing-scopes-04.log 2>&1
```

- 02: deliberately TERM-interrupted (timeout PID 14844), exit 143. Generic
  f_equal was expanding a large nested guard formula; not a compiler rejection
  or elapsed timeout. Explicit formula-constructor congruence avoids it.
- 03: exit 0, original guarded typing-step scoping, three closed reports.
- 04: exit 0, final original typing_formula scope extraction, four closed reports.

Fresh model audit (absolute build directory allocated by mktemp):

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-typing-scopes-fresh.5zd5EZ --display=short --no-buffer -j2 @theories/ZFC_model/audit > /tmp/pts-rk-material-typing-scopes-fresh.log 2>&1
```

Full local CI, exit 0, actionlint and all 215 stages including pristine upstream:

```sh
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-typing-scopes-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-typing-scopes-ci.log 2>&1
```

Independent original-core recursive kernel check and inventory comparison,
both exit 0: unchanged upstream functional_extensionality_dep, no unsafe checks:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-typing-scopes-fresh.5zd5EZ/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-typing-scopes-core-kernel.log 2>&1
cmp /tmp/pts-rk-material-typing-scopes-core-kernel.log docs/direct-r-handoff/verification/bzc-material-context-2026-10-15/pts-rk-material-context-core-kernel.log
```

Original kernel/arithmetic/normalization/vendor sources unchanged. The
original kernel matches pristine upstream exactly. Shell syntax and scoped
whitespace checks pass. No admissions, new axioms, Abort, disabled checks or
functional_extensionality occur in the new source.

Source SHA256: 08234f1231b5dad2eefd495e39586239bc1d76400067a8abcf0e4b4463579c23.
