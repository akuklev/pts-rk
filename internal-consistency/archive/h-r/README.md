# Archived edition through H and R

[Earlier paper (PDF)](Internal-consistency.pdf) · [Editable source](Internal-consistency.tex) · [Rocq sources](../../../theories/self_consistency/hw_transfer/FiniteReflection) · [Verification receipt](../../../docs/direct-r-handoff/verification/finite-reflection/receipt.json)

Fix classical double-negation elimination in the metatheory. In [Witness.v](../../../theories/self_consistency/hw_transfer/FiniteReflection/Witness.v), `witness` is a dependent pair. Its first projection has type `Term nat 0`; its second derives the original empty-context typing at `classifier classic`. The classifier depends on a checked H proof of the transferred checker sentence. The same classifier serves every proof number and trace.

[Use.v](../../../theories/self_consistency/hw_transfer/FiniteReflection/Use.v) contains three ways to check the claim.

- `trace_exact` identifies existence of a trace with acceptance of the original binary Bottom checker. The checker also has [quotation and soundness theorems](../../../theories/self_consistency/ExplicitBinaryProofs.v).
- `application` types an application of an alleged counterexample's refutation to this very witness at the original Bottom. [Trace.v](../../../theories/self_consistency/hw_transfer/FiniteReflection/Trace.v) uses both input numbers in the same model.
- `at_level` applies a specialization function to the witness and obtains the readout for any prescribed finite level. [Specialize.v](../../../theories/self_consistency/hw_transfer/FiniteReflection/Specialize.v) also refutes a false test sentence outright at level zero.

The construction uses certified searches for the H certificate and the annotated term. The artifact supplies their definitions and typing proofs. Checking this particular witness independently would require exporting the annotated term and its classifier.

The manuscript gives the first-order conservation and self-consistency statements from [Pakhomov's paper, §5](https://arxiv.org/abs/1907.00877v2). In the restored Hw bundle their sources are `rocq/EAHReverseTranslation.v` and `rocq/HConsistencyNativeComplete.v`. See the [transfer handoff](../../../docs/direct-r-handoff/verification/hw-transfer-2026-11-30) for the bridge to the actual PTS checker.

## Reproducing the earlier proof

Use the repository's [pinned Rocq environment](../../../docs/DirectR-CI.md) and restored optional Hw development. The verification command below uses the load path from the previous [integrated target verification](../../../docs/direct-r-handoff/verification/step3-rank-fragment/README.md). Substitute the directory printed by that verification for the final argument when rebuilding on another machine.

```sh
python3 -B docs/direct-r-handoff/verification/finite-reflection/verify.py \
    _build/rank-fragment-dec3/target-8sxvfz3z
```

The verifier compiles all seven companion modules in a fresh directory, checks them with the kernel, compares the assumption context with a fresh pristine build, and records the hash or direct check of every loaded object. Its receipt and evidence archive are written in the directory it prints. The distributed [evidence archive](../../../docs/direct-r-handoff/verification/finite-reflection/evidence.tar.gz) contains the actual commands, sources, reports and object coverage.

```sh
bash internal-consistency/build.sh --archived
```

The typesetting script checks all 32 Rocq extracts verbatim before building. It uses the original paper's Markdown class, preamble, typography, author metadata format and bibliography style. The build matches the source files against their verification hashes. It checks every badge destination and reads the attached archive back from the finished PDF. It needs Python 3, LuaLaTeX, latexmk, Biber, minted and the packages listed in the [original paper's build notes](../../../latex/README.md). Set `HW_ROCQ` to the bundle's `rocq` directory if it is installed outside the restored project cache. The build directory printed on startup contains the TeX log and auxiliary files.

The companion [typechecker by normalizing substitution](../../../normsubst-typechecker/README.md) reads annotated PTS-rk terms and returns the β-normal forms of the subject and its inferred type. Its [literate Kotlin kernel](../../../normsubst-typechecker/typechecker.lkt) occupies 80 nonempty lines, excluding tests. Its [WASM translation](../../../normsubst-typechecker/archive/base255/typechecker.wat) occupies 223 nonempty lines in WebAssembly Text Format and assembles to a 1635-byte module with WABT 1.0.39.
