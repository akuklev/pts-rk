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

### Sizing the checker arena from the input

The shipped checker uses a fixed 64 MiB arena. A prototype sized it once before loading each certificate and reused it between calls. For an input of $n$ words, $8n$ words suffice when that capacity is addressable. The input, binder context, rank index and signature each occupy at most $n$ words. Every parsed node consumes at least two input words and allocates at most two four-word tree records of its own. Comparing previously parsed terms allocates no records.

The prototype added six nonempty lines to the literate checker and eleven across the two host drivers. The Wasm memory declaration changed on one line. Both backends accepted 40 MiB and 65 MiB single-entry certificates and a 36,000,016-byte certificate with 1.5 million entries. Each also rejected a copy of every certificate with an out-of-range rank index in the final entry. On the M1 Pro, warm median times for the published consistency witness were 161 µs (fixed) and 159 µs (input-sized) in Wasm, and 56 µs and 53 µs on the JVM. These timings exclude allocation and input transfer.

For the 65 MiB input the prototype provisioned 520 MiB. On the JVM a larger array must be allocated and initialized when the previous one is too small. The prototype capped the arena at 32,767 Wasm pages to keep byte lengths within the signed 32-bit interface. Host memory and recursion depth also limit the certificates it can check.

The next independent implementation question is the parallel checker. Sections 5 and 6 give the mathematical construction and the existing Python examples model its routing. An executable active-pair implementation could measure interaction counts and link occupancy.
