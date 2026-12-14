# Signed equations for two dependent cuts

`ManuscriptPricedJoin.Private.construct` compares the actual results `T` and `Y` of two full cutoff-zero substitutions. In a single source raw/six pair it takes `Cuts.side` for each substitution, a signed body equation at depth `Succ n`, and a signed operand equation at `n`. The operand equation runs from the operand of the first cut to that of the second. Its six numerical premises put the two erased bodies, the two erased operands, and both input equation keys below `Q(h) = 2^(2^h)`.

The continuation receives the new raw and six models, both literal `Code` rows for `T` and `Y`, and a signed equation between those same erasures. Its key is bounded by `Family.price h = Q(273h + 582)`. The raw width, six width, and selected contracta contribute nothing to that expression. EA constructs the scratch models from the seed `(V + W) + Family.price h`. The raw width is `it2560(seed)` and the four six widths are `it512`, `it2048`, `it3584`, and `it4226` of the same seed. [Private construction](Private.v) · [Three contextual lifts](Assembly.v) · [Input and output heights](Family.v)

| Callable result | Signed key bound | Required equation |
| --- | --- | --- |
| `Join.finish` | `Q(h+15)` | A path ending at the redex for one actual substitution |
| `Join.contracta` | `Q(h+21)` | A path between the redexes for two actual substitutions |
| `Merge.rows` | `Q(h+21)` | Two lifted application paths meeting at the right lambda applied to the left operand |
| `Common.erased` | `Q(17h+41)` | One operand path, with the same erased body on both sides |

The first three estimates charge the physical fields and incoming signed keys at `Q(h)`. The common-body specialization takes the original erased cuts and scopes with explicit receiving room. It lifts the operand proof under the common lambda once and writes both beta steps. [Signed keys](Join.v) · [Application paths](Merge.v) · [Common body](Common.v)

The local single-job check used Rocq 9.2 with OCaml 4.14.2 and existing dependency objects. All ten compiled modules exited zero and all ten requested transitive assumption reports closed. The source and object digests, compiler commands, exit codes, and logs are retained here. The combined registered build and pristine comparison are tracked by the integration owner. [Receipt](verification/receipt.json) · [Direct compiler logs](verification/direct-checks.tar.gz)
