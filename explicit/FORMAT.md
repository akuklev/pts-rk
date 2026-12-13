# XPR4 certificates

XPR4 encodes an ordered list of closed PTS-rk judgments with their typing and conversion evidence. The checker reads one certificate from standard input. The elaborator can write it directly into a pipe.

| Field | Bytes | Encoding |
|---|---:|---|
| Magic | 4 | ASCII `XPR4` (hex `58 50 52 34`) |
| Entry count | 4 | Unsigned big-endian |
| Constructor tag | 1 | Ordinary term 0–5, explicit proof 0–7 |
| Universe rank | 8 | Big-endian integer in 0…2⁶³−1 |
| Local or global index, path length, reduction mark | 4 | Unsigned big-endian |

Fields are adjacent. Each entry consists of a raw statement and an explicit proof at binder depth zero. The tag and the expected kind of node determine exactly which fields follow. For example, an ordinary application has two term children, while a proof of an application has two term children followed by two proofs. Reading the last child completes the node. Paths carry their step counts. The enclosing syntax determines binder depth. Global indices start at zero and refer to completed entries. EOF follows the final proof, or the count in an empty certificate.

The 26 bytes below encode 𝒰₀ : 𝒰₀. Each universe consists of its tag and its rank.

```text
58 50 52 34   00 00 00 01
00   00 00 00 00 00 00 00 00
00   00 00 00 00 00 00 00 00
```

XPR4 supersedes XPR3. Regenerate older certificates from their normsubst inputs with the elaborator. The wire tags are the declaration-order ordinals of `Term.TAGS` and `Proof.TAGS`. A subscript + means the binder depth increases by one.

| Tag | Raw term fields | Explicit proof fields |
|---|---|---|
| 0, universe | Numerical rank | Numerical rank |
| 1, variable | De Bruijn index | De Bruijn index |
| 2, application | Function, argument | Raw domain, raw codomain₊, explicit function, explicit argument |
| 3, lambda | Domain, body₊ | Explicit domain, raw body type₊, explicit body₊ |
| 4, product | Domain, codomain₊ | Explicit domain, explicit codomain₊ |
| 5, global | Earlier entry index | Earlier entry index |
| 6, cast | — | Source path, target path, explicit target type, explicit subject |
| 7, abbreviated application | — | Earlier product entry index, explicit argument |

A path stores its step count and a raw starting term. Each step stores a zero-based **preorder node index** in its source followed by the full raw result of that contraction. Each constructor counts as one node for purposes of numbering. The two paths in a cast must finish at syntactically identical terms. The checker accepts any common reduct.

The elaborator reads the normsubst wire directly. The subject precedes the classifier. Both are prefix trees with one-byte tags 0–4. A universe carries base-255 digits as bytes followed by a zero byte, a variable carries a four-byte little-endian index, and each binary constructor carries its two annotated children. The elaborator's one-entry output preserves both the literal classifier and the term obtained by erasure, including every lambda domain.

## Module interface

The command-line checker consumes stdin sequentially. On the JVM, `Term.read(s)` reads one prefix tree from a `DataInputStream`. Tags use `readUnsignedByte()`, four-byte fields use `readInt()` with unsigned widening, and ranks use `readLong()`. The verifier checks scope, typing and conversions on those values. The Wasm checker exports `checkStdin()` and imports `stdin.read(offset, capacity) → count`. The host writes up to `capacity` bytes at `offset` in exported linear memory and returns the count, with zero at EOF. The checker keeps up to one 64 KiB page of input, retains a partial field across refills and grows the statement and binder tables as needed.

For the preloaded checker and the elaborator, before copying input bytes, call `ensure(ceil(byteLength / 8))` on the module. For chunked preloading, pass the cumulative word count before each append. The first byte goes at offset zero in the exported `memory`. Obtain a fresh view of `memory.buffer` after any call that may grow memory, including `elaborate`. The checker exports `check(byteLength)`, returning 1 on acceptance. The elaborator exports `elaborate(byteLength)`, returning the byte offset of the result, and `outputSize()`, giving its length in bytes. Copy the result before loading the next input. Each entry point resets its scratch state. A failed requirement traps. The host runner reports malformed data with exit code 1 and arena or stack exhaustion with exit code 2. A resource failure gives no decision on the judgment.

Both Wasm arenas grow up to 32,767 pages. The streaming input page shares that space with working storage. The elaborator writes fields in prefix order and publishes the completed judgment after elaboration succeeds.
