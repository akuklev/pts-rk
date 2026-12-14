# Shared syntax of the PTS checker sentence

The saved plan expands to `PTSHw.HWFormulaC.encoded_C` in the complete extracted Hw comparison. Its 32,052 chronological rows occupy 780,598 bytes (200,825 bytes compressed). The root is row 32,051 with arity zero. Maximum row arity is 18. The original reader accepted the file and its binder-capture mutation failed the same equality comparison. The successful comparison took 8.039 CPU seconds. [Plan](encoded-C.cts.gz) · [Verification receipt](receipt.json) · [Run log](run.log)

The uncompressed plan's SHA-256 is `82552f1e2d770493f6e0d12bb9410f3eb9f3f23d930ca94aa9ffbe7f4669aa50`.

## Exactness and scope

* `matrix_exact` proves literal expansion for every scoped PTS predicate matrix in an arbitrary finite slot environment. `application_exact` allows repeated and permuted arguments to a shared child. Its premise supplies an actual lookup for each in-scope slot. Under a binder the new index is zero, the old indices shift together, and the anchor for false shifts with them.
* `checker_exact`, `checker_matches` and `checker_closed` specialize this construction to the actual arithmetic checker matrix and its two outer binders. Rocq recursively checked both proof and extraction roots across 290 libraries. The four printed assumptions reports closed. The whole-context footer matched the earlier formula audit's pristine footer. The build uses the original generic declarations and proof through `cts_matches_exact` from `ConsistencyTargetSharing.v`, compiled under the local name `HwSharingCore`. Its two H-specific corollaries are outside this build. [Rocq proof](PTSPlan.v)
* For the file check, Rocq extracts the actual `ArithmeticCheckerArithmetization.A`. This executes the original term graphs, trace flattening and 81-clause program. Identical PTS predicate constructors share one identifier. One extraction of `HWFormulaCodec.matrix` emits the support-normalized rows. A separate extraction builds the ordinary Hw formula using the original Hw datatype. At anchor depth d every slot function is the d-fold lift of identity, so the matrix calls can reuse a result at the same predicate identifier and depth. Each comparison uses the bundled, unchanged extracted `cts_matches` on all of the decoded plan and the shared literal formula. The only changed reader wiring supplies this PTS sentence to its existing `read` function. [Extraction and target identity](ExtractInput.v) · [Reader and matcher invocation](run.ml)

## Replay and serialization boundary

From the repository root with the restored Hw workspace, compiled bridge dependencies and pinned local toolchain, run the following in Bash. The final comparison checks the archived bytes against a fresh generation.

```sh
evidence=docs/direct-r-handoff/verification/hw-transfer-2026-11-30/sharing
scratch=$(mktemp -d)
bash "$evidence/build.sh" "$scratch"
gzip -dc "$evidence/encoded-C.cts.gz" | cmp - "$scratch/encoded-C.cts"
```

The verified artifact is the closed TPred source sentence in Hw's existing `cts1` format. The Rocq theorems cover its mathematical constructor. The concrete file-to-plan link uses the OCaml reader and extracted comparison, with constructor interning and memoization in the producer and reference build. A kernel proof about the literal serialized bytes would additionally need a verified decoding of those bytes or a kernel-checked witness binding those rows to the plan. The Hw formula codec and Hilbert/MM0 proof formats take different inputs. A consumer requiring the flat formula code, the translated H target, or proof lines still needs its own serialization step.
