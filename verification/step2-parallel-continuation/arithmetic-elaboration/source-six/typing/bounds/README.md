# Which source number pays for classifier comparison?

The source variable is the newest variable in the one-declaration context
`[Π U₀ U₀]`. Its displayed classifier has a direct product formation at
grade 1 in the same context. `FormationBound.actual` proves that both
quotations compute their respective original `Tree` rows and that the
formation's encoded proof number exceeds the variable's proof number.
`FormationBound.no_physical_formation` rules out every grade for a formation
of that classifier in the physical subtrees of the variable quotation.
The example uses the project's original checker, quotation, and numerical
pair encoding. It constructs the product formation directly.

`Unavoidable.every_formation` strengthens the numerical result to every
quoted original formation of that classifier in the same context, including
the output of `Formation.lookup_formed` and `Regular.regular`. The source
variable has binary pairing depth 22. Every typing of the product in this
context has pairing depth at least 32. The proof follows the mandatory
context and product children and works through arbitrary trailing conversions.

For a fixed well-typed empty-context sort, `arbitrary_formation k`
constructs a checked formation with proof number greater than any supplied
`k`. Each extra layer is a real conversion with a reflexivity premise.
This also applies when `k` is chosen as a function of a fixed source root.
It refutes a uniform bound over arbitrary supplied formations.

The native callers in `source_decoration/Elaboration.v` make the distinction
relevant. The older-variable branch of `under_binder` compares a generated
`lookup_formed` proof to the supplied formation via renaming. The application
branch of `lift_typing` sends `regular p1` into inspection, selects the domain
and body formations and instantiates the body against the supplied formation.
The abstraction branch builds a product formation. The conversion branch
uses the endpoint formations of its equality child. The physical principal
application comparison itself uses the actual operator and operand pairs.

`HeightQuery.read` bounds the two codes independently by
`2^(2^h)` and `2^(2^k)`, and uses the comparison digit at rank `h+k`.
Its other bounded quantifiers, literal original rows and source-tag rows
are retained. `HeightCredit.descend` proves inside EA that every slot of an
original node which fits successor credit fits the predecessor credit.
`HeightCredit.no_node` eliminates the zero-credit node. The concrete
regenerated product fits credit equal to the original variable's code by
`FormationBound.selected_credit`.

To use the existing two-source-length comparison interval, a caller must
select formations carrying credits whose sum fits that interval, in a
checker containing the actual formation and tag rows. Original proof codes
at physical children already lie below the source root. A regenerated
formation requires a constructor or structural bound of its own. If the
caller quantifies over every supplied formation in its checker, the checker
width alone only bounds that formation by the checker width.

From the repository root, run the independent fresh check with a pinned
receiving build and an existing scratch parent.

```sh
python3 verification/step2-parallel-continuation/arithmetic-elaboration/source-six/typing/bounds/verify.py _build/rocq-dev-step2-receiving _build/manuscript-arithmetic-elaboration
```

The [native producer probe](Canonical.v) applies the universal lower bound
to the exact calls `Formation.lookup_formed valid fzero` and
`Regular.regular original`. Both specialization reports closed. Its
[compiler receipt](canonical-probe.json) pins the three imported objects.
