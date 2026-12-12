# Development handoff

The 12 December 2026 draft of **Explicit PTS-rk** is a research manuscript with partial executable tests. The main open implementation task is an end-to-end verifier. No proof assistant development, executable certificate checker or interaction-net runtime is included.

## What the checker is meant to decide

In the [original PTS-rk](https://arxiv.org/abs/2610.25085), checking an ordinary judgment can require deciding β-convertibility. The draft asks the producer to give explicit annotations and, at each cast, two lists of marked single β-contractions ending at a common reduct. The checker verifies those contractions and the equality of the endpoints. Theorem 1 relates explicit judgments and ordinary judgments by erasure and lifting. Finding a decoration can be much more expensive than checking one.

The two certificate formats differ in what can be shared. A tree certificate contains the literal types needed for each comparison. In a compact certificate a later entry may refer to a preceding closed statement and use its product annotation by reference. Balanced and serial representations describe how either format reaches the checker.

## Where the bounds come from

| Manuscript location | Argument to preserve |
|---|---|
| §2, Theorem 1 | Verify explicit contexts, weaken declared types at variable uses and erase casts. The two paths can have zero steps. |
| §3, Theorem 2 | For tree certificates, charge each comparison to a literal demand of bounded multiplicity. Check substituted lengths before scanning or allocating. This gives linear word time. |
| §4, Theorem 3 | For compact certificates, charge a scan of statement \(S_i\) to each abbreviated use. The bound is \(O(n+\sum_i u_i\lVert S_i\rVert)\subseteq O(mn)\). The MetaMath Zero comparison concerns this upper bound. |
| §5, Theorem 4 | Test substitutions against closed targets. Split the bodies at approximately \(\sqrt n\) and reuse one test per large pair. The compact bound is \(\widetilde O(n^{3/2})\) work and polylogarithmic span. |
| §6, Theorem 5 | Replace indexed reads with partner exchanges. Decode serial bits, pair adjacent roots bottom-up and run the balanced checker. A checker with access only to the head must examine the end marker on valid inputs. |
| §6.1 and §7 | The separate square layout accounts for propagation delay on hardware provisioned for a given input length. The interaction count alone gives no estimate of energy use. Section 7 compares the models. |

Here \(n\) counts certificate words including proofs and statements, \(m\) is the maximum statement length with a minimum of one, and \(u_i\) counts abbreviated applications of theorem \(i\). For the serial stream \(w(n)=c\lceil\log_2(n+2)\rceil\) with fixed integer \(c\ge2\) large enough for the encoding. The bit count \(B=n\,w(n)\) excludes the final marker. The paper claims optimal \(\Theta(B)\) parallel time on valid serial inputs and \(\widetilde O(B^{3/2})\) work for compact certificates. The lower bound relies on the unindexed single-head interface and rejection of malformed lengths.

## What has been exercised

The included test run uses fixed seeds. Its baseline is 298 serial input cases, square layouts through 4,096 lanes, 50,000 inline substitution checks, 60,620 negative and 22,484 positive closed-target comparisons, and 108 batched read cases. The native source parser counts 5 theorems, 26 displays, 23 cross-references and 13 citation occurrences. Counts can change as the paper develops.

The tests use Python lists and trees to compare individual algorithms against simple reference operations. The routing checks model values at the leaves. They do not execute the active-pair rules. The paper contains mathematical arguments for the complexity bounds. They have not been mechanically verified.

## Sequential implementation

The [checker](checker.lkt) implements the rules for closed certificates, including rigid globals, abbreviated application and marked conversions. The [elaborator](elaborator.lkt) reads the ordinary native subject and classifier and emits one closed entry. [FORMAT.md](FORMAT.md) specifies their shared word encoding. Reproduce the Kotlin/Wasm agreement, acceptance and rejection tests with `make kernel-test`. The two listings and the updated paper are included.

The [consistency example](examples/consistency.xpr) checks in both runtimes. Independent erasure of this file reproduces the published 1,930 bytes. The 61,432-byte file has no casts. Other tests exercise genuine conversion on both sides, a step inside an annotation, capture avoidance and malformed theorem references. The benchmarks in the paper measure verification only. Both kernels use a bounded arena and native call stack.

### Storage and command-line pipelines

A JVM invocation constructs a fresh `Typechecker` or `Elaborator` with its own cursors and `ArrayList<Int32>`. The JVM maps this list to fastutil’s primitive `IntArrayList` with initial capacity for 16,384 words. Wasm stores that many packed words in a 64 KiB page. On the JVM the checker reads stdin into a byte array. The elaborator accepts stdin or a named file. The checker uses a little-endian word view and the elaborator reads the bytes directly. Both use stable offsets into separate scratch storage. Wasm reads until EOF through its host. The 32-bit interface allows 32,767 Wasm pages in total. The checker uses linear workspace; elaborator space also depends on the reduction paths it constructs.

On an Apple M1 Pro with JBR 25 and a 256 MiB heap, the preloaded consistency example took 94.7 µs to check and 66.1 µs to elaborate. Rebuilding the preceding fastutil version with its input and scratch in a single list gave 79.2 µs and 65.5 µs in the same comparison. The medians cover three JVMs per operation, each with 1,500 warm-ups and nine timed batches of 300 calls. The benchmark thread allocated zero bytes per warmed kernel call in both versions. These timings exclude file and stream input, process startup and first growth.

Both directions of the JVM/Wasm pipeline reproduce the 61,432-byte consistency certificate. Both checkers accepted a 65 MiB single-entry rank-dictionary specimen via stdin and rejected it after the proof’s final rank index was changed from 1 to 2. Run `make kernel-test` to check the routine fixtures, arena growth, both binary pipelines and rejection without output.

The next independent implementation question is the parallel checker. Sections 5 and 6 give the mathematical construction and the existing Python examples model its routing. An executable active-pair implementation could measure interaction counts and link occupancy.
