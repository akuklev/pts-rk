# Direct annotated-PTS witness pilot

The [proof modules](../../../../theories/self_consistency/direct_witness/README.md) construct the rank-five classifier, independent ground attackers, and a source-sensitive, twice-used application in the U₄ continuation. No closed inhabitant of the direct consistency classifier has been constructed.

## What was replayed

The extractor traverses the actual scoped Rocq ASTs. It emits two original terms, the subject followed by its independently specified classifier. After writing the file, the encoder reads it back and compares every constructor, variable index and universe rank with the extracted stream. The unmodified normalizing-substitution Wasm module checks each claimed pair. Four small examples also run its synthesis entry point and compare the entire normal subject and classifier. [Rocq extraction](Replay.v) · [Wire encoder and readback](emit.ml) · [Wasm invocation](check.mjs)

| Case | What it tests |
| --- | --- |
| Original and processed applications | The changed argument and the unchanged original dependent result type. Both synthesize the same normal subject and classifier. |
| Symbolic application, once and twice | The signed comparison must point backwards for the result classifier and forwards for the subject. |
| First-order application, once and twice | The codomain and actual operand remain in the explicit substitution. The next invocation reuses the typing and the subject comparison of the first one. |
| Invariant formation and delivery | The packet forms at U₄. A concrete instance also goes through the literal historical continuation at its generated output code. |
| Two source applications | Six original typing judgments seed the example. There is no output row in the initial facts. The returned packet opens its suspension to meet the second application's independently specified dependent domain. |
| Identity instruction and a true query | A real graph constructor executes, followed by the full standard attack constructor specialized at the true arithmetic query `w = 0` with `p=w=0`. The latter inhabits the arrow from that query's classifier to Bottom. |
| Hereditary substitution | Substituting the identity for F in λy.F y exposes a redex below the lambda. The rank-stratified Rocq worker computes the original identity at arbitrary outer depth. The Wasm execution on the closed application agrees with the separately emitted identity, on both output fields. |
| Negative controls | The processed example paired with a universe as its claimed type and the untyped self-application δδ both return rejection. A separate Rocq proof transports a signed comparison with a non-normalizing intermediate. |

The ordinary **published** proof query uses a genuine quoted identity derivation and a constructive search for a suitable accepting trace. The specialization and its typing were checked symbolically. The payload encoding of its proof number is 1,091 bits, with an additional sentinel. Expanding it as a unary input requires at least 2^1091 constructors before adding any trace information. The flat positive replay uses the smaller true query above. [Positive and negative observations](../../../../theories/self_consistency/direct_witness/Observation.v) · [Exact resource bound](../../../../theories/self_consistency/direct_witness/Size.v)

## Development checks

A first size proof let the reducer unfold the entire numerical identity code. We stopped that local compilation and proved the bound for a symbolic binary derivation before specializing it to the identity. The corrected proof measures the literal payload in milliseconds. One intermediate extraction used a snapshot taken before the hereditary control was added. It reported the missing module. The final proof build compiled the complete module set together. The first OCaml wire-readback build found a host integer type mismatch. The corrected decoder reads four unsigned index bytes explicitly. The replay resumed after checking the hashes of all fresh proof objects and the completed kernel report.

## Reproduction

Use the repository's pinned Rocq switch, a supported Node installation and WABT. First build the pilot with `bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/{Reading,Put,Images,InSlot,FamilyBoundary,Size,Hereditary}.vo`. Pass the resulting absolute `build/default/theories` directory to the separate acceptance run.

```sh
python3 -B docs/direct-r-handoff/verification/direct-witness-pilot/verify.py \
  /absolute/path/to/build/default/theories --wat2wasm /absolute/path/to/wat2wasm
```

The verifier creates a fresh focus build, checks every imported object directly or against a prior accepted digest, compares the kernel context with pristine upstream, and records the separate Rocq and Wasm commands. The archive contains the exact subject-and-classifier bytes for every example, with the tested WAT and assembled Wasm. Linear memory is recorded after each check. It measures the Wasm arena, which is only one part of total process memory. [Receipt and measurements](receipt.json) · [Source, artifacts and logs](evidence.tar.gz)
