# XPR2 certificates

XPR2 is the version-two wire format used by the explicit sequential checker. It encodes an ordered list of closed PTS-rk judgments together with their explicit typing and conversion evidence.

All integers are nonnegative signed 64-bit little-endian words. Counts, references and offsets must fit the input or the table to which they refer. Each input is one certificate ending at EOF. The checker takes its certificate exclusively from stdin. The elaborator can also read a named input file. The elaborator can send its binary output directly to the checker.

On the JVM, `readBytes()` loads the input into one byte array. The checker views it as little-endian 64-bit words and builds ordinary Kotlin term objects. Its binder context and statement table hold references to those terms. The elaborator decodes a buffered stream into ordinary terms and builds decorated proofs and reduction paths as algebraic data. Only the serialized output occupies a fastutil `LongArrayList`, initially sized for 8,192 words. Both Wasm modules start with one 64 KiB page. Input must fit in memory before checking begins, and reading stdin can require a temporary buffer. The Wasm host appends chunks directly to linear memory and grows the same memory for scratch records. The elaborator retains the constructed proof and patches subtree ends before it writes the result. The Wasm arena grows in 64 KiB pages up to 32,767 pages (2 GiB minus one page), keeping byte lengths and offsets within the signed 32-bit interface. This is a limit on input **plus workspace**. Available host memory and call-stack depth also constrain individual runs.

1. Header word `0x0000000032525058`, the four ASCII bytes `XPR2` followed by four zero bytes.
2. Entry count.
3. For each entry, a raw statement at depth zero followed by an explicit proof at depth zero. Global indices start at zero and refer to completed entries. The checker consumes every complete word and ignores a final fragment of one to seven bytes.

For example, the eight words `XPR2 | 1 | 0 5 0 | 0 8 0` encode the single judgment 𝒰₀ : 𝒰₀. The two universe nodes end at offsets 5 and 8. Each contains the rank itself, in this case zero.

Ranks range from 0 to 2⁶³−1. The elaborator reads the original normsubst rank digits and writes the value as one word. Regenerate older XPR1 examples from their normsubst inputs with the elaborator.

Each raw or explicit node starts with a tag and an **exclusive end offset in words from the beginning of the file**. Fields then appear in the following order. A subscript + means the binder depth increases by one. The tables spell out the distinction between an ordinary annotation and a checked subderivation.

| Tag | Raw term fields | Explicit proof fields |
|---|---|---|
| 0, universe | Numerical rank | Numerical rank |
| 1, variable | De Bruijn index | De Bruijn index |
| 2, application | Function, argument | Raw domain, raw codomain₊, explicit function, explicit argument |
| 3, lambda | Domain, body₊ | Explicit domain, raw body type₊, explicit body₊ |
| 4, product | Domain, codomain₊ | Explicit domain, explicit codomain₊ |
| 5, cast | — | Source path, target path, explicit target type, explicit subject |
| 6, global | Earlier entry index | Earlier entry index |
| 7, abbreviated application | — | Earlier product entry index, explicit argument |

A path stores its step count and a raw starting term. Each step stores a zero-based **preorder node index** in its source followed by the full raw result of that contraction. The tag and end offset together represent one node for purposes of numbering. The two paths in a cast must finish at syntactically identical terms. The checker accepts any common reduct.

The elaborator reads the normsubst wire directly. The subject precedes the classifier. Both are prefix trees with one-byte tags 0–4. A universe carries base-255 digits as bytes followed by a zero byte, a variable carries a four-byte little-endian index, and each binary constructor carries its two annotated children. The elaborator's one-entry output preserves both the literal classifier and the term obtained by erasure, including every lambda domain.

## Module interface

Before copying input bytes, call `ensure(ceil(byteLength / 8))` on the module. For chunked input, pass the cumulative word count before each append. The first byte goes at offset zero in the exported `memory`. Obtain a fresh view of `memory.buffer` after any call that may grow memory, including `elaborate`. The checker exports `check(byteLength)`, returning 1 on acceptance. The elaborator exports `elaborate(byteLength)`, returning the byte offset of the result, and `outputSize()`, giving its length in bytes. Copy the result before loading the next input. Each entry point resets its scratch state. A failed requirement traps. The host runner reports malformed data with exit code 1 and arena or stack exhaustion with exit code 2. A resource failure gives no decision on the judgment.
