# Observing an evaluator proof in a chosen algebra

A graph row `claim p x y` says that program `p` on input `x` returns the tree `y`. The open question in milestone 3 is how an annotated PTS program can use a hypothetical success row to recover source evidence. The two refuters here operate on arbitrary symbolic trees. The input calculus is the original annotated PTS-rk. The executable checks use the normalizing-substitution Wasm typechecker. [Roadmap](../../../../docs/direct-r-handoff/DIRECT-WITNESS-ROADMAP.md) · [Independent replay](../../../../docs/direct-r-handoff/verification/direct-algebra/)

## Why the old six-state table fails

The original Church tree takes an algebra with carrier `A : U₀`. For closed, typed `f : A → A`, a collision on two β-distinct elements implies that `f` identifies every pair of elements. Normalize the carrier, function and arguments. A normal element of this carrier cannot be a lambda. Substituting it into the normal function body preserves normality. If two resulting normal bodies coincide, an occurrence of the argument would force the two substituted elements to coincide. This proves the collision theorem in Rocq using the normalization theorem for the original calculus. [Rigidity.v](Rigidity.v)

Fix the left input of the previous six-state transition table to state zero. The resulting unary map sends states two and three to the sink. These states must differ because a further transition distinguishes rejection from the sink. Constancy of the unary map identifies more states and ultimately forces the rejecting state and sink to coincide. This excludes every closed carrier with the required β transition equations. Other possible uses of the old graph proof remain open. [Six.v](Six.v)

## Two internal refutations

The alternative tree accepts a carrier in `U₂`. The graph proof takes a carrier, a leaf value and a binary operation, then an indexed predicate and its eleven evaluator methods. Each method receives fields interpreted in the selected algebra. For every concrete program and input, `Algebra.evaluation` builds annotated proof syntax for the actual output at either supported predicate rank. [Algebra.v](Algebra.v)

* `Nil.rejects_any_fork` consumes a proof claiming that the constant empty program returns a fork. Both branches of that fork and the input are arbitrary terms. Its observer reads the opcode and the root constructor of the claimed result. Instantiating all three variables with the empty tree gives the closed refuter `Nil.at_empty`. [Nil.v](Nil.v)
* `Midpoint.rejects_any_fork` proves the same statement for sequential composition of the empty program and identity. The first premise supplies a proof that the intermediate value cannot be a fork. The identity premise transfers this exclusion to the final result. Both premises use the same intermediate value, supplied by the sequence rule. The observer packages these implications at a fixed rank. [Midpoint.v](Midpoint.v)

## Agreement with published inputs

`Comparison.reader` interprets a new proof in the old constructor algebra. The translation is uniform on symbolic trees. For every finite tree it yields an old proof at precisely its original quotation. A structural generator also promotes an old tree to the new carrier, and this promotion agrees with quotation on every generated tree. [Comparison.v](Comparison.v) · [Raise.v](Raise.v)

For each published query and each pair of numbers, `Published.specialize` turns evidence in the new reading into an attack on the existing experimental classifier. An actual accepted trace supplies that evidence, and applying the attack to any inhabitant would give a closed term of Bottom. The old classifier binds the original success premise internally. Using its variable as a proof in the new reading still requires a reverse implication. Even its restriction to the smallest false empty-program claim entails the outstanding original refuter. The direct inhabitant remains open. [Published.v](Published.v)
