# Separate BZC development and internal typing bounds — 20 October 2026

Checkout: `/Users/akuklev/air/pts-rk`, branch `main`, HEAD
`ffa7131be99bcbef3f1a787fce23126c3d310811`. The GitHub API identifies this
as the current head of upstream PR #1. Existing dirty user work is preserved.
No commit, push, merge, or public PR update was requested or performed.

## Layout and exact proof boundary

Restore `theories/ZFC_model` exactly to that committed revision. Its tracked
contents have no diff against HEAD, and no BZC-library dependency was added.
`frozen-zfc-manifest.txt` records the committed blobs. Preserve all 44 later
bounded-definition/material-deduction modules in `theories/BZC_model`, library
`PTSrkBZCModel`. A programmatic comparison confirmed all 44 proof bodies
identical after ignoring their `Require Import` statements. Original
intent-to-add entries were transferred to the new paths only after checking
that every old index entry was the empty placeholder blob. No actual staged
proof contents were removed. All unrelated user changes remain intact.

The new `MaterialTypingBounds` derives original typing-input bounds INSIDE
`MaterialSetTheory.derives MaterialZermelo.BZC` from the literal final
`BoundedTyping.typing_formula`, using its least certificate, fixed point,
and internally derived node injectivity. It derives the declaration's
H-bound and removes that premise from `validity_extension_bounded`.
Original denotation, decoded membership, semantic value/code bounds and
child/hierarchy/code bounds remain explicit. This does not finish internal
family totality or soundness of the model in BZC + GCH + V_(omega+omega).
No native typing agreement, Ens soundness or semantic completeness supplies
the new material deductions. No admissions, new axioms, changed PTS rules,
unsafe checks or new goal assumptions were introduced.

## Toolchain and compilation

Use the existing pinned environment:

```sh
export PATH=/Users/akuklev/.local/share/pts-rk-ci/bin:$PATH
export OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam
export OPAMSWITCH=pts-rk-ci
```

Rocq 9.2.0, OCaml 4.14.2, Dune 3.23.1; pinned Stdlib 9.1.0 and
Equations 1.3.2+9.2. No package installation. `versions.log` retains output.

Fresh pre-edit baseline, exit 0, 864 closed reports:

```sh
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-baseline.Ce548l @theories/ZFC_model/audit
```

Exact command and full output: `baseline-command.txt`, `baseline.log`,
`baseline-exit-code.txt`. No compiler error occurred.

Fresh post-separation build, including the new proof, exit 0, 869 closed
reports:

```sh
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-split.VAAGHc @theories/ZFC_model/audit @theories/BZC_model/audit
```

Exact command, output and status: `build-01-command.txt`, `build-01.log`,
`build-01-exit-code.txt`. The first complete build of the new proof passed.

The separate compiler audit `AUDIT.v` checks four new public types plus the
unchanged original soundness theorem, and prints their transitive
assumptions. It exits 0, with five closed reports. Exact command and output:
`types-command.txt`, `types.log`, `types-exit-code.txt`.

## Kernel and source checks

`kernel-command.txt` records recursive checking of `PTSrk.Ranks`, the
unchanged `PTSrkModel.ModelSoundness`, and the new
`PTSrkBZCModel.MaterialTypingBounds`, with all five project/vendor loadpaths.
The check exits 0 (`kernel-exit-code.txt`); output is retained in `kernel.log`.
Its context inventory contains only the unchanged upstream
`functional_extensionality_dep`, with no type-in-type, unsafe (co)fixpoints
or assumed positivity.

Independent core checks compare the pre-edit and post-edit compiled kernels:

```sh
opam exec -- rocq check -silent -o -Q /tmp/pts-rk-bzc-baseline.Ce548l/default/theories PTSrk PTSrk.Ranks
opam exec -- rocq check -silent -o -Q /tmp/pts-rk-bzc-split.VAAGHc/default/theories PTSrk PTSrk.Ranks
cmp core-baseline-kernel.log core-current-kernel.log
```

Both independent core checks and their byte-for-byte comparison pass, exit 0.
Raw inventories and comparison exit code are retained separately. Existing
upstream context-level functional extensionality must be distinguished from
closed theorem-level assumption reports; no added kernel axiom is licensed.

`bash -n tools/ci-check-direct-r.sh` passes. All 45 BZC stage targets have
actual source files. No stage was removed: 44 followed the move, one was
added. Scoped whitespace and unsafe-source scans pass. This turn does not
claim a complete staged CI run or remote CI success. Historical logs retain
their original paths. `bzc-source-sha256.txt` records all 45 proof inputs.

## Next proof obligation

Use the newly derived typing scopes/bounds to continue the internal
typing/validity induction, deriving the remaining semantic and child/code
guards and the actual `MaterialDenotationFamily.totalF` premise on typed
valid inputs. Internal normalization/soundness and material cardinal/GCH/
hierarchy bridges remain open. Preserve the exact injection-gap GCH meaning.

Next exact targeted command in the pinned environment:

```sh
opam exec -- dune build theories/BZC_model/MaterialTypingBounds.vo
```

For fresh assumption evidence, allocate a new absolute build directory and
compile both model audits as above. Closed Rocq assumptions alone do not
prove the remaining whole-model reduction.
