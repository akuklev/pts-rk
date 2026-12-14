# Priced principal extraction at a processed application

Import `Source`, `State` and `Result` from `ManuscriptPricedGeneration`. The top-level call is

```coq
Source.from_children G e a fn arg W R h Z
  raw op val dn cn opfit argfit caller use
```

The operator and operand are the literal `Site.child` judgments on their independent original, six-rule and label tables. Both use the same depth and contexts. The operator has subject `λ A.b`, label `λ(grades ca cb).hb`, and the caller’s product classifier. Its certificate may have any number of outer conversions. The operand has the caller’s domain and decoded domain grade. The original model at `W,R` supplies the two `Natural` rows for the caller’s grade codes. Each child key and the whole caller product must fit `Double.ceiling h`.

The continuation receives the context extension, three table codes, their bounds at `Supply.price U`, the three models and one `Result.result`. Here `U` is the let-bound `Source.width` at the renamed input. `Source.at_children` writes into an existing receiver with the same width allowance. `Generation.from_models` serves callers whose two paired rows already reside in a common bank.

`Result.read` opens ten witnesses in order.

| Slot | Witness |
| --- | --- |
| 0 | Principal body classifier B |
| 1, 2 | Decoded principal domain and codomain grades |
| 3 | Principal body certificate k |
| 4, 5, 6 | Erasures of principal and caller domains, then signed key between them |
| 7, 8, 9 | Erasures of B and caller codomain, then signed key at successor depth |

`Result.rows` contains both paired judgments, both grade-code identities and both decoded-grade identities. The domain path runs from the principal domain to the caller domain. The operand write reverses that path to construct its concrete conversion certificate. The codomain path runs from the bare principal classifier to the bare caller classifier. Both paths and all four selected erasures reside in the final six-rule table.

Writing Q for `Double.ceiling` and g for `State.bill h`, the bounds are `Succ k ≤ opKey`, `k ≤ Q(h)`, `B ≤ Q(h)`, both projected keys at most `Q(g)`, and the written operand key at most `Q(Domain.height (Add h g))`. The witness numbers, graph rows and prices refer to the same certificates. The result stops before substituting the operand into the body or writing a result conversion at the application.

The local receipt records the single-job direct compiles of all nine units, ten closed assumption reports, exact compiler arguments, earlier failed stages and source/object hashes. The integration run owns the combined registered and pristine checks.
