# Chosen full-tag weakening at a dependent product

`ManuscriptCompoundWeak.Site.at_binder` returns the literal original rows
`Shift[0;U;L]` and `Substitute[0;U;F;Y]`. Here `U` is the chosen full
operand, `L` is the chosen full tag after insertion, `F` is the selected
dependent family, and `Y` is the independently selected result. The family
has raw form `Π X:Uᵢ . #1`. Its operand has raw form `Π Y:Uₖ . var j`.
The original operand shift determines the changed variable under the binder.
The principal result product contains the selected lifted operand's key in
its literal slot 8. [Site.v](Site.v)

For each of those four terms, `Physical.view` takes the independent measured
typing, an inspected original rule-4 reference node, its original typing row
and height, and the same-subject comparison window. It extracts the two
physical child typings. `Physical.formed` opens an existing
`Faithful.formed` with its measured height. `Readback` identifies the sort
and variable child tags through arbitrary conversions and uses
`Comparison.from_trees` to identify the independent selection at the same
subject. The window uses the sum of the two supplied heights.
[Physical.v](Physical.v) · [Readback.v](Readback.v)

The operand and its lift need matching domain and codomain grade values.
The family and its result need the same two agreements. Given agreement of
decoded values, `Physical.ranks` copies the two original `Natural` rows
from the actual product guard and aligns them with the tagger registers.
The action also takes the sort numeral, the index-one numeral, the raw
operand shift and `Code[U]`. It constructs `Code[L]` from the shift.
The shift receiver needs `Workspace.price B ≤ W` for the two full operand
sizes bounded by `B`. The cut receiver needs `Workspace.price Q ≤ Z`,
`W ≤ Z`, and `ArithmeticSerializationBounds.limit W ≤ Z`.
The cut base `Q` covers one, the full operand, family and result.
`Actions.shift` also works at an arbitrary cutoff.
[Actions.v](Actions.v) · [Site.v](Site.v)

## Converted example

Over any originally well-formed prefix, extend by `Z:Uⱼ`. The operand
`Π Y:Uₖ . Z` has type `U_max(1,j)`. The source family in the operand
context is `Π X:Uᵢ . #1`. Its result is `Π X:Uᵢ . (Π Y:Uₖ . #2)`.
Each of the four explicit formation proofs converts its classifier to
`(λ _:U₀ . Uₐ) U₀` by symmetry of typed β and converts back. The target
product has its own typing derivation. `Converted.application_original`
constructs the dependent application judgment in the original PTS by
declaring its function in the prefix. [Converted.v](Converted.v)

`Example.checked` installs the actual full and mark rows and the exact
measured height on all four quoted keys. It returns both original raw
actions for any independently supplied native result derivation, including
`Converted.result_proof`. Its premises are the raw, tagger and height
models, certificate and height room, and the explicit scope, shift and
cut width bounds. The quoted test constructs the scope and both actions.
`Example.from_original` packages the corresponding `Faithful.formed`
when the quoted original typing row is installed in that receiver.
[Example.v](Example.v)

The symbolic endpoint still requires the principal reference typings,
their comparison windows and the grade agreements. Construction of these
four references with a uniform physical height allowance from an arbitrary
original application remains open. The example uses externally fixed
native proofs and the displayed receiver fees.

## Verification

The joint targets in this directory are `Physical.vo`, `Site.vo` and
`Example.vo`. They import all six modules. The single-job direct run used
Rocq 9.2 and produced fourteen closed assumption reports. The private
load path was `-Q _build/dec2-compound-weak ManuscriptCompoundWeak`.
The receipt pins final source, object and log hashes and the command archive.
Combined candidate/pristine acceptance and registration belong to the parent
run. [Receipt](verification/receipt.json)
