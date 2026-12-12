# XPR1 certificates

All integers are unsigned 32-bit little-endian words. Counts, references and offsets must fit the input or the table to which they refer. Construction and checking use one 64 MiB arena each and the host call stack. The checker reads the whole file, starting at byte zero.

The shipped checker uses one arena word per input word and reserves another per input word for the binder context. The rank dictionary, signature and term records also occupy this arena. Every certificate it accepts is therefore strictly smaller than 32 MiB. A smaller certificate can also exhaust the arena or the host call stack.

1. Four ASCII bytes `XPR1`.
2. Rank count, then the ranks in strictly increasing numerical order. Each rank is a length in words followed by that many digits, each stored in one word. Digits range from 1 to 255, most significant first, in bijective base 255. Rank zero is the first entry and has zero digits. Include every computed product rank the file needs. Sort tokens refer to ranks by zero-based table index.
3. Entry count. Every entry consists of a raw statement at depth zero followed by an explicit proof at depth zero. Global indices start at zero and must refer to a completed entry. The final field ends at EOF.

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

Place the input at offset zero in the module's exported `memory`. The checker exports `check(byteLength)`, returning 1 on acceptance. The elaborator exports `elaborate(byteLength)`, returning the byte offset of the result, and `outputSize()`, giving its length in bytes. Copy the result before loading the next input. Each entry point resets its scratch state. A failed requirement traps. The host runner reports malformed data with exit code 1 and arena or stack exhaustion with exit code 2. A resource failure gives no decision on the judgment.
