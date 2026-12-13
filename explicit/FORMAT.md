# XPR3 certificates

XPR3 encodes an ordered list of closed PTS-rk judgments with their typing and conversion evidence. The checker reads one certificate from standard input. The elaborator can write it directly into a pipe.

| Field | Bytes | Encoding |
|---|---:|---|
| Magic | 4 | ASCII `XPR3` (hex `58 50 52 33`) |
| Entry count | 4 | Unsigned little-endian |
| Constructor tag | 1 | Opcode 0–7 |
| Exclusive end of a node | 4 | Unsigned absolute byte offset from the beginning of the certificate |
| Universe rank | 8 | Little-endian integer in 0…2⁶³−1 |
| Local or global index, path length, reduction mark | 4 | Unsigned little-endian |

Fields are adjacent, including at unaligned addresses. Immediately after the count come the entries, each a raw statement and an explicit proof at binder depth zero. Each node starts with its tag and end offset. Parsing its fields must finish at that exact offset. The enclosing syntax determines binder depth. Global indices start at zero and refer to completed entries. EOF follows the last proof, or the count in an empty certificate. The four-byte end field bounds the total length at 2³²−1 bytes. Runtime memory and call-stack limits can be smaller.

The 34 bytes below encode 𝒰₀ : 𝒰₀. The first universe ends at byte 21 and the second at byte 34. Spaces and line breaks show the field boundaries.

```text
58 50 52 33   01 00 00 00
00   15 00 00 00   00 00 00 00 00 00 00 00
00   22 00 00 00   00 00 00 00 00 00 00 00
```

XPR3 supersedes XPR2. Regenerate older examples from their normsubst inputs with the elaborator. Within each node the fields occur in the following order. A subscript + means the binder depth increases by one.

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

The command-line checker consumes stdin sequentially. On the JVM, `DataInputStream` reads each tag as an unsigned byte. The decoder reverses the byte order of `readInt()` and `readLong()` fields to obtain their little-endian XPR3 values. The XPR3 decoder checks field and node boundaries and delivers one statement and proof at a time. The verifier checks scope, typing and conversions on those values. The Wasm checker exports `checkStdin()` and imports `stdin.read(offset, capacity) → count`. The host writes up to `capacity` bytes at `offset` in exported linear memory and returns the count, with zero at EOF. The checker keeps up to one 64 KiB page of input, retains a partial field across refills and grows the statement and binder tables as needed.

For the preloaded checker and the elaborator, before copying input bytes, call `ensure(ceil(byteLength / 8))` on the module. For chunked preloading, pass the cumulative word count before each append. The first byte goes at offset zero in the exported `memory`. Obtain a fresh view of `memory.buffer` after any call that may grow memory, including `elaborate`. The checker exports `check(byteLength)`, returning 1 on acceptance. The elaborator exports `elaborate(byteLength)`, returning the byte offset of the result, and `outputSize()`, giving its length in bytes. Copy the result before loading the next input. Each entry point resets its scratch state. A failed requirement traps. The host runner reports malformed data with exit code 1 and arena or stack exhaustion with exit code 2. A resource failure gives no decision on the judgment.

Both Wasm arenas grow up to 32,767 pages. The streaming input page shares that space with working storage. The elaborator buffers the encoded output to fill in each node’s end offset before writing the completed judgment.
