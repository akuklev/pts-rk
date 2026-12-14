# Physical comparison by certified height

`ManuscriptHeightComparison.DepthQuery.level e V H r` is bounded. Its 15
registers range over both proof numbers, the common original depth,
context and subject, both classifiers, the decoded depth, the two pairs
of subject-tag fields, the digit and the two height budgets. The matrix
requires both original typing rows, both actual `Depth.tree` rows, the
two source-tag rows, the common original `Natural` row, the digit and
the equation that the two budgets add to `r`.

`DepthQuery.read` yields equality of the full subject tags and the signed
classifier family at the digit for that sum. `History.induction` derives
bounded course-of-values induction for this precise matrix. Its step
receives the strict prefix at the same source and site tables.
`ChildRead.physical` enters one actual child on either side of a comparison.
`PairRead.physical` enters a child on each side with the old source and
tag rows for those two children. Both readers return the actual child
comparison and pay a fee up to 16,384 positions at the parent digit.
They can read proof numbers above the original source code. Applications
to generated proofs require their actual height, original and tagging rows.

`ManuscriptApplicationComparison.Application.from_children` handles the
two principal application clauses on equal raw subjects. It reads both
actual operator typing rows and takes the two child comparison results.
It derives the equality of the parent subject tags and a `StagePacket`
at the two literal substituted result classifiers, uniformly for all
independently chosen zero-tag erasures in the fixed site tables.
`CodomainPacket.allocated` spends 7,944 stages on product opening and
projection. `InstancePacket.from_scopes` spends 3,752 on instantiation.
The public root supplies `Agreement.agrees` from the registered erased
substitution development. `Application.fits` proves the cost fits the
comparison slot in object EA.

The source and tag rows in `DepthQuery` share one original context,
subject and checker. A faithful extension with a distinct context still
needs the corresponding-context renaming action. The [generated comparison roots](../generated/README.md) now construct the
equality packet from the physical child and pay both conversion
orientations at the literal parent digit.

The fresh stage list and its literal theorem probes are in
[roots.json](roots.json). The standard single-job Dune targets precede
the fresh compiles, kernel coverage by checked object or pinned digest,
and a fresh pristine comparison. With a completed normal build, run

```sh
python3 verification/step2-parallel-continuation/arithmetic-elaboration/source-six/typing/verify.py _build/rocq-dev-step2-receiving _build/manuscript-arithmetic-elaboration verification/step2-parallel-continuation/arithmetic-elaboration/source-six/typing/stage/roots.json
```
