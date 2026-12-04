# Internal original validity — 2026-10-15

Parent bbed0780ec37b314ff8073d659a2d3f798af8363. Existing dirty work,
intent-to-add files, unrelated logs and .lia.cache preserved. No staging,
commit or push requested or performed. Initial status retained separately.

## Proof boundary

MaterialNodes derives injectivity, construction from ordered pairs, and
existence for the LITERAL BoundedWeakening.nodeF triple code. The independent
material calculus and original pair encoding are unchanged.

MaterialSemanticValidity derives bounds and both original scoping guards
from the actual positive validity rule and from the FINAL original validity
formula, by its least-certificate fixed point and internal node injectivity.
No particular invariant is supplied as a hypothesis; no native agreement or
ambient soundness discharges an internal proof.

MaterialValidityConstructors derives both original positive rule branches
and final empty/extension validity. Empty validity constructs its least-set
witness from Power Set and bounded Separation. Extension reuses the parent's
actual least-set witness and its derived fixed point. Explicit premises:

- Power H and the original child's scope/field bounds and node membership in H.
- Empty branch: actual empty scope/context/valuation fields.
- Extension branch: original parent validity; declaration/head membership
  in H and declaration code in omega_codes; actual successor/context/valuation
  code shapes, original declaration denotation, and decoded membership.

The extension proof derives parent scope/field bounds and parent-node
membership in H; these are not extra assumptions. No operation table,
native soundness, Choice, GCH or hierarchy premise is used in these deductions.
The original extension guard premises must still be established throughout
the internal typing/weakening/substitution induction. Denotation-family
totality, internal soundness/normalization and material cardinal/GCH/hierarchy
bridges remain open. This is NOT the full BZC model reduction.

## Environment and incremental checks

All commands run at the repository root with:

```sh
export OPAMROOT="$HOME/.local/share/pts-rk-ci/opam"
export PATH="$HOME/.local/share/pts-rk-ci/bin:$PATH"
```

Baseline (cached), exit 0:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer @theories/ZFC_model/audit > /tmp/pts-rk-material-validity-baseline.log 2>&1
```

Incremental Dune command, with module and attempt substituted as below:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialNodes.vo > /tmp/pts-rk-material-nodes-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 180 dune build --display=short --no-buffer theories/ZFC_model/MaterialSemanticValidity.vo > /tmp/pts-rk-material-validity-NN.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 90 dune build --display=short --no-buffer theories/ZFC_model/MaterialValidityConstructors.vo > /tmp/pts-rk-material-validity-constructors-NN.log 2>&1
```

Node attempts: 01 exit 1 (redundant pair rewrite), 02 exit 0 (injectivity),
03 exit 0 (all three endpoints).

Semantic-validity attempts: 01 exit 1 (incorrect nested alias); 02 timeout
124 at 180s (excessive normalization); 03 exit 1 (manual output basename
mismatch); 04 diagnostic exit 0 with a temporary Show/Abort, NOT verification
of the unfinished theorem; 05–07 exit 1 (weak-map/cast/up3 normalization);
08 exit 0 (two reports); 09 exit 1 (uninferrable Formula placeholder);
10 explicitly SIGTERM-interrupted for profiling (Dune exit 1, compiler PID
91601); 11 timeout 124 at 60s (generic f_equal expanding a large certificate);
12 exit 0 (four reports); 13 exit 0 (seven reports). Explicit congruence
fixes the resource issue. No diagnostic Abort remains in the source.

Constructor attempts: 01 Dune timeout limit 180, explicitly SIGTERM-interrupted
for profiling (Dune exit 1, compiler PID 92644); 02 manual timeout 124 at
60s (unfolded shifted certificate); 03 manual exit 0 (empty branch, two
reports); 04 manual exit 1 (missing Equations tactic import); 05 Dune exit 0;
06–10 Dune exit 1 respectively (context placeholder, implicit fold, unmatched
fold, missing BoundedFormulas import, native cut tactic instead of material
cut); 11 Dune timeout 124 at 90s; 12 manual timeout 124 at 90s (rewriting
the entire contextual proof type); 13 manual exit 1 (redundant node rewrite);
14 manual exit 1 (uninferrable theorem arguments); 15 Dune exit 0, four
closed reports. A contextual valid_witness helper avoids rewriting the
context itself and preserves the literal final formula.

Manual profile command (constructor attempts 02–04, 12–14; limit 60 only
for 02, otherwise 90):

```sh
opam exec --switch=pts-rk-ci -- timeout 90 rocq c -time -Q _build/default/vendor/zfc ZFC -Q _build/default/theories PTSrk -Q _build/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q _build/default/theories/ZFC_model PTSrkModel -o /tmp/MaterialValidityConstructors.vo theories/ZFC_model/MaterialValidityConstructors.v > /tmp/pts-rk-material-validity-constructors-NN.log 2>&1
```

Semantic profiles 04/11 use the same Q paths with MaterialSemanticValidity
as source/output basename and limits 180/60 respectively. Failed profile
03 instead requested /tmp/pts-rk-material-validity-profile.vo and was
rejected for basename mismatch. Manual basename-masking/loadpath warnings
are retained. Final fresh Dune compilation uses the proper library binding.

## Fresh checks

Fresh build directory allocated with
`mktemp -d /tmp/pts-rk-material-validity-fresh.XXXXXX`:

```sh
opam exec --switch=pts-rk-ci -- timeout 1200 dune build --build-dir /tmp/pts-rk-material-validity-fresh.IohERo --display=short --no-buffer -j 2 @theories/ZFC_model/audit > /tmp/pts-rk-material-validity-fresh.log 2>&1
DIRECT_R_LOG_DIR="$PWD/_build/local-ci-logs/bzc-material-validity-2026-10-15" bash tools/check-local-ci.sh > /tmp/pts-rk-material-validity-ci.log 2>&1
```

Fresh model build exits 0, 841 closed reports. This reruns Print Assumptions
from source in a fresh absolute build directory; it is not cached success.

Fresh public-type and recursive model kernel commands:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq c -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/theories PTSrk -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/theories/ZFC_model PTSrkModel -o /tmp/pts-rk-material-validity-fresh.IohERo/AUDIT.vo docs/direct-r-handoff/verification/bzc-material-validity-2026-10-15/AUDIT.v > /tmp/pts-rk-material-validity-types.log 2>&1
opam exec --switch=pts-rk-ci -- timeout 300 rocq check -silent -o -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/vendor/zfc ZFC -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/theories PTSrk -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/theories/NormalizationComplexity PTSrk.NormalizationComplexity -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/theories/ZFC_model PTSrkModel PTSrkModel.MaterialNodes PTSrkModel.MaterialSemanticValidity PTSrkModel.MaterialValidityConstructors PTSrkModel.ModelSoundness > /tmp/pts-rk-material-validity-kernel.log 2>&1
```

Public-type audit exits 0 with 16 closed transitive reports: all 14 new
endpoints, prior bounded formula choice and unchanged original native
typing soundness. Exact formula definitions and constructor premises are
printed in the retained types log. Recursive model kernel check exits 0:
only the unchanged upstream context functional_extensionality_dep, no
type-in-type, unsafe fixpoints or assumed positivity. This context inventory
is distinguished from the closed transitive endpoint reports.

Local CI exits 0: actionlint and all 211 stages pass (212 TSV lines including
header). Pristine upstream commit 723cf2ec61c737ae82ba33d2e7db44f650122b0e.
The three new stages are 06zzbzs-material-nodes,
06zzbzt-material-semantic-validity and 06zzbzu-material-validity-constructors.
No stage removed/weakened; no hosted CI run is claimed.

Versions: Rocq core/runtime 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2,
OCaml 4.14.2, Dune 3.23.1, opam 2.6.1; complete pinned package inventory
retained in versions.log. The smaller supplementary version query used
coq-equations (an obsolete package name), so does not list Equations;
the full CI inventory correctly lists rocq-equations.

Source sizes and SHA256:

```text
106 MaterialNodes.v 944d54c52492330cb6e6f67c3dec25b0a7178c2edbfedce943b74135bc9a2082
241 MaterialSemanticValidity.v d160ae8e2a60df89f0ff6321215f223303f6956a8bf9ba7e535b626d1443b09d
249 MaterialValidityConstructors.v e3713083405a1eb027e085ca59673caad46e61c06235878fcc6d1a26e0159d7a
```

Integrity commands, all exit 0:

```sh
git diff --exit-code -- 'theories/*.v' ':!theories/*/*.v' theories/Interpretation_of_R theories/NormalizationComplexity vendor/zfc
git diff --exit-code 723cf2ec61c737ae82ba33d2e7db44f650122b0e -- 'theories/*.v' ':!theories/*/*.v'
git diff --cached --stat
bash -n tools/check-local-ci.sh tools/ci-check-direct-r.sh
git diff --check -- AGENTS.md theories/ZFC_model/MaterialNodes.v theories/ZFC_model/MaterialSemanticValidity.v theories/ZFC_model/MaterialValidityConstructors.v theories/ZFC_model/dune tools/ci-check-direct-r.sh
```

Original kernel/arithmetic/normalization/vendor sources unchanged; original
kernel sources match pristine upstream. Cached diff empty. New source scan
finds no admission, axiom, Abort or disabled checks.

Independent core kernel command, exit 0:

```sh
opam exec --switch=pts-rk-ci -- timeout 180 rocq check -silent -o -Q /tmp/pts-rk-material-validity-fresh.IohERo/default/theories PTSrk PTSrk.Ranks > /tmp/pts-rk-material-validity-core-kernel.log 2>&1
cmp /tmp/pts-rk-material-validity-core-kernel.log docs/direct-r-handoff/verification/bzc-material-model-closure-2026-10-15/pts-rk-material-model-closure-core-kernel.log
```

Inventory byte-identical to the preceding checkpoint, only the unchanged
upstream context functional_extensionality_dep; no unsafe fixpoints,
type-in-type or assumed positivity.
