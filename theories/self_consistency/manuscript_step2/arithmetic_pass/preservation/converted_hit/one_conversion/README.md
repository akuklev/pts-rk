# Exact body of a converted abstraction

`SourceExact.from_children` runs priced generation on the two independently accepted post-child rows. Its additional input is a single object-EA equality describing the processed operator certificate.

```
a[10] = CConversion[A0; State.full(a); CAbstraction[ca; cb; A; b; B; k]; ep]
```

The other inputs are Cicero's original raw model, operator and operand rows, two decoded grade rows and the three entering prices for the operator key, operand key and caller product. The proof allocates the common source and destination models internally, at the same width as `ManuscriptPricedGeneration.Source.from_children`.

The continuation receives the three table codes and their bounds, the final models, and `Pinned.packet` at the stated family `B` and body key `k`. In that context `Pinned.read` supplies the original `Result.rows` at a single witness vector `v`, followed by the two equalities `v[3] = k` and `v[0] = B` under the reader's renaming. A consumer can now transport a physical leaf tag on `k` to the body selected by generation.

`Conversion.open_key` recovers the introduction typing and both erasures from the outer conversion, including the signed tree with literal witness `ep`. `Lambda.open_key` reads the introduction's six fields and aligns its actual body certificate and family with slots five and four. `Project.compare` takes the two projections of that same tree with the raw and six widths of the original source. `InstallExact.write` retains both identities during insertion of the converted operand and the paired body.

`A0`, `B` and `ep` range over arbitrary object terms. The single-conversion shape is the scope of this endpoint. Deletion of a selected leaf additionally uses its sort, variable or product tag.

The [verification receipt](verification/receipt.json) records the source and object hashes, compiler arguments and eight closed assumption reports from an isolated incremental build.
