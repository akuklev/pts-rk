# XPR1 certificates

XPR1 is the version-one wire format used by the explicit sequential checker. It encodes an ordered list of closed PTS-rk judgments together with their explicit typing and conversion evidence.

All integers are unsigned 32-bit little-endian words. Counts, references and offsets must fit the input or the table to which they refer. Each input is one certificate ending at EOF. The checker takes its certificate exclusively from stdin. The elaborator can also read a named input file. The elaborator can send its binary output directly to the checker.

Both programs start with capacity for 16,384 words. This occupies one 64 KiB page in Wasm. On the JVM each application owns a fastutil `IntArrayList` with a 64 KiB initial array of primitive integers. The literate programs address it as `ArrayList<Int32>`. On the JVM, `readBytes()` loads the input into one byte array. The checker views the array as little-endian 32-bit words. The elaborator reads bytes directly. Both keep generated records in a separate word list. Input must fit in memory before checking begins, and reading stdin can require a temporary buffer. The Wasm host appends chunks directly to linear memory and grows the same memory for scratch records. The elaborator retains the constructed proof and patches subtree ends before it writes the result. The Wasm arena grows in 64 KiB pages up to 32,767 pages (2 GiB minus one page), keeping byte lengths and offsets within the signed 32-bit interface. This is a limit on input **plus workspace**. Available host memory and call-stack depth also constrain individual runs.

1. Four ASCII bytes `XPR1`.
2. Rank count, then the ranks in strictly increasing numerical order. Each rank is a length in words followed by that many digits, each stored in one word. Digits range from 1 to 255, most significant first, in bijective base 255. Rank zero is the first entry and has zero digits. Include every computed product rank the file needs. Sort tokens refer to ranks by zero-based table index.
3. Entry count. Every entry consists of a raw statement at depth zero followed by an explicit proof at depth zero. Global indices start at zero and must refer to a completed entry. The final field must consume the last complete word. The elaborator emits whole words. Both checker implementations ignore a trailing fragment of one to three bytes.

For example, the bytes `XPR1` followed by the words `1 0 | 1 | 0 7 0 | 0 10 0` encode the single judgment 𝒰₀ : 𝒰₀. The separators are for readability. Each universe node refers to rank zero, and its exclusive end is 7 or 10 respectively.

Each raw or explicit node starts with a tag and an **exclusive end offset in words from the beginning of the file**. Fields then appear in the following order. A subscript + means the binder depth increases by one. The tables spell out the distinction between an ordinary annotation and a checked subderivation.

| Tag | Raw term fields | Explicit proof fields |
|---|---|---|
| 0, universe | Rank index | Rank index |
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

Before copying input bytes, call `ensure(ceil(byteLength / 4))` on the module. For chunked input, pass the cumulative word count before each append. The first byte goes at offset zero in the exported `memory`. Obtain a fresh view of `memory.buffer` after any call that may grow memory, including `elaborate`. The checker exports `check(byteLength)`, returning 1 on acceptance. The elaborator exports `elaborate(byteLength)`, returning the byte offset of the result, and `outputSize()`, giving its length in bytes. Copy the result before loading the next input. Each entry point resets its scratch state. A failed requirement traps. The host runner reports malformed data with exit code 1 and arena or stack exhaustion with exit code 2. A resource failure gives no decision on the judgment.
