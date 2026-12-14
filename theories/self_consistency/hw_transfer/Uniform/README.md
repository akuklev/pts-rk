# The uniform Robinson-R branch guard

The public sentence `Selector.finite_branch` says that some member of
`Selector.good` has a successor outside that class. The companion sentence
`Selector.closed_branch` asserts successor closure. Both are closed formulas
of the functional Robinson R used by `DirectRTheorem7`. Named registers in
the source expand to the project's scoped de Bruijn syntax.

## Relation to the primary sources

Pakhomov invokes Visser's local finite satisfiability theorem for the
interpretation from H into R. In the converse direction he describes arithmetic
on finite ordinals in H. The restored Hw coverage inventory records the
H-to-R direction as U56. The project's `Fragments.CodedFragments` supplies
the external finite-fragment models. [Pakhomov, Appendix A, p. 24](https://arxiv.org/pdf/1907.00877v2#page=24)

Visser's proof works inside an interpretation of R*. In Theorem 5.1 the local
test at a bound includes bounded commutation of model assignments and
satisfaction, a greatest covered axiom index and a least suitable model code.
A separate local test gives the arithmetic recursion laws. The downward
closure of these tests defines his class. Failure of successor closure
identifies a unique endpoint and hence a chosen model. Successor closure gives
an interpretation of partial arithmetic, followed by a further interpretation
of Q and a Henkin–Feferman construction on definable cuts. The preprint uses
order defined by an additive witness. This project has a primitive order and
builds the needed comparison and discreteness into its class.
[Visser, *Why the theory R is special*, Theorem 5.1](https://research-portal.uu.nl/en/publications/why-the-theory-r-is-special/)

## Checked specialization

At each height `m`, the project's enumerated Ackermann domain has size
`FiniteCodes.tower (S m)`. `Selector.level m z` is a single arithmetic
formula with two free term arguments. Four quantified numbers encode the
doubling and rank graphs by divisibility. A fifth holds the final exponent.
The formula checks both initial values, functionality within the capacity,
doubling up to that exponent, rank iteration up to the requested height and
the final power giving the capacity. It requires the height, one and the
capacity itself to be admitted by the primitive order. Every pair of admitted
keys must be comparable. Each intermediate rank transition reads its power
inside the checked exponent interval. [Certificates.v](Certificates.v)

| Declaration | What it establishes |
|---|---|
| `FiniteTable.encode` | Every finite numerical graph has concrete divisor parameters. The representation agrees on all entries of the declared rectangle. |
| `StandardLevel.standard` | At every externally fixed height, R proves the level formula with the actual tower capacity. |
| `Capacity.reject_zero` | R refutes a proposed zero capacity at any height term, including an open term. |
| `Validation.level_size` | In standard arithmetic, every satisfying tuple in the literal formula has the correct tower capacity. It covers arbitrary numerical tables. |
| `Standard.all_standard`, `Standard.zero_good` | R proves class membership of each standard numeral, including zero, using its own order schemes. |
| `UniformReadback.Boundary.unique`, `above_standard` | R proves uniqueness of a boundary and proves it above each given standard numeral. These use the checked downward closure in `UniformTarget.Cut`. |
| `UniformReadback.Boundary.level_from_good`, `split_exact` | R extracts a capacity witness from class membership and proves the equivalence of successor closure with the negation of the finite branch. |

Two small regressions determine the admission and range guards. A proposed
zero capacity once made functionality vacuous on nonzero results. At height
4 a power table once admitted the rank path 0,1,2,4,2 and the wrong final
capacity 4 by reading a power outside its checked interval. The last
transition visits an exponent exceeding 2. `Validation.no_foldback` rejects
every such standard numerical proposal. The R deduction `Capacity.reject_zero`
also covers nonstandard data.

## Remaining interpretation work

The current class uses a height certificate for a specific model family.
A boundary yields a unique height endpoint and an existential capacity and
table receipt. Selecting uniquely usable model parameters inside that branch,
certifying reset and compositional satisfaction on variable formula codes,
and verifying every translated H axiom still require object deductions.
On the successor-closed branch the independent `UniformTarget.Successor`
development derives the nine axioms of partial arithmetic. The ensuing Q
interpretation, definable consistency cuts, and Henkin model construction
remain separate. Thus these guard deductions can be supplied to a branch
combinator while the interpreted model and the manuscript's J remain open.
