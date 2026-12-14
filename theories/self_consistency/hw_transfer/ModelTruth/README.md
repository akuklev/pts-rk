# Finite relations for the Hw interpretation

`Source.run` selects one relation for an externally supplied Hw formula on a bank satisfying `ModelQuery.Physical.certificate`. Its callback receives the relation, its bound, and `Source.represents`. The caller can then choose any admitted free parameters. `Source.at_parameters` allocates their assignment code and derives the functional-R biconditional between its incidence in that same relation and the renamed, literal `fm v (Check.expand q)`. For formulas, `q = TableHierarchy.Language.interpret p fresh vars`. [Source.v](Source.v)

| Input to the compiler | Meaning |
| --- | --- |
| `names` | Ordered source object-register names. They must cover `Translate.parameters p fresh vars`. That list itself always works. |
| `cert` | One deduction of the fixed `Physical.certificate` in the receiving world. |
| `width` | `Syntax.room w (length names + Syntax.depth (Translate.query names p fresh vars))`. The depth counts the binders introduced to read hierarchy-graph witnesses. |
| Source header | Source fields 0, 1, 2, 3 agree with bank fields 0, 5, 6, 11 respectively. These give the object top, common diagram period, membership payload and hierarchy payload. |
| Free parameters at readback | Each actual source value at register `20+i` for `i` in `names` has an object-R deduction of its object bound. |

`Bridge.formula` gives the R biconditional with `ModelQuery.Syntax.direct` for any stack aligned on the used free names. `Bridge.term` gives it for `Language.read_term` with a continuation on equality, membership and hierarchy queries. It preserves the positive graph existential for each occurrence of the unary hierarchy function. Under a named binder the compiler pushes its name and resolves references to the most recent binding. Both directions for conjunction and existence use the actual classical deduction rules of functional R. Inputs outside the H signature follow the existing interpretation's bottom case. [Translate.v](Translate.v) · [Bridge.v](Bridge.v) · [Connectives.v](Connectives.v)

## Closure and width

`Algebra.run` derives the quantified complement of an input relation on an arbitrary table satisfying the two fixed closure guards. Its output relation is chosen before the assignment, the newly bound object and the updated assignment. `AlgebraSeed.ground d s` proves those guards in R at each standard nonempty domain size `d+1` and slot width `s`. There are `(d+1)^s` assignments and one mask for every subset of them. `Arrows.valid` and `Arrows.ground` supply the literal binary implication guard for every standard bank agreeing on the first five fields. [Algebra.v](Algebra.v) · [AlgebraSeed.v](AlgebraSeed.v) · [Arrows.v](Arrows.v)

The fixed compiler certificate also checks atomic relations for arbitrary coordinate pairs, the physical digit reads, existence of updated assignments, and copying of the retained digits. Under a binder, radix push drops the oldest coordinate. `Slots.represents` and `Slots.at_code` prove truth at every valuation and every in-range assignment code for each standard Hw formula within its positional width. `Slots.omitted_coordinates` proves the precise limitation in the genuine two-element model. For every fixed standard width `s`, two valuations with the same first `s` coordinates disagree on equality of variables `s` and `s+1`. The selected compiler uses the per-formula room premise above. [Slots.v](Slots.v)

`Slice.ground` gives a fixed bounded R check of total, single-valued push and relative subset closure on the same standard bank as `Algebra.laws`. For any input relation, assignment and old set, one returned element has the prescribed column for every object and its push. The witness comes from the actual Appendix A membership relation. `Slots.separate` specializes this construction to arbitrary standard formulas. The selected separation consumer can use the independently provided `ModelData.Slice.at_parameters` for the actual pointer-table bank. Instantiating the literal Hw separation axiom, including its de Bruijn renaming, is a separate consumer. [Slice.v](Slice.v) · [Slots.v](Slots.v)

## Prefix evidence

`Read.prefix` reads each accepted original finite-prefix axiom at every standard valuation. `Certificate.ground k` verifies the compiled bounded test for prescribed external prefix `k`. `Fixed.read` can read an arbitrary symbolic valuation from the uniform check given a listed index row. Establishing agreement of the entire index table with syntax at a symbolic cutoff is a further premise of that approach. The relation compiler instead recurses externally on the supplied formula. [Read.v](Read.v) · [Certificate.v](Certificate.v) · [Fixed.v](Fixed.v)

The private Rocq 9.2 check covered all fifteen modules and their transitive imports. The receipt pins the sources, compiled objects, commands and kernel log, with the comparison against the pristine PTSrk context. [Receipt](verification/receipt.json) · [Compressed logs](verification/kernel-evidence.tar.gz)
