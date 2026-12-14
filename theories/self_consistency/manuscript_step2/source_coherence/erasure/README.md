# Six-rule erasure of a zero-rank source

`Erasure.from_rows` takes an original `Scope[n;x]` and the literal `Untagged.row V H x v`. In any receiving original and six-rule tables with sufficient width, EA obtains a single bounded `w` with all three properties below. The six-rule model uses the receiving original table as its service. [Erasure.from_rows](Erasure.v) · [Window.result and Window.open_result](Window.v)

- The six-rule table contains the actual opcode `Code[n;v;w]`.
- The receiving original table contains `Scope[n;w]`.
- `Storage.paid x w` charges the output code to the original source.

`Total.construct` allocates both tables internally at `U = Window.width W V`, where `W` and `V` are the two input widths. The original and six-rule table numbers are each bounded by `capacity (Succ U)`. The output is bounded by `U`. If both input widths fit `z`, then `Total.fixed_height` proves `U ≤ iterate 576 z`. `Total.universal` closes the corresponding universally quantified object-EA existence sentence. [Allocation and height](Total.v)

The induction follows strict children of the original scope row and the matching children of the zero-rank graph. The product clause obtains both original `Shift` rows, installs the six-rule product erasure on the two literal rank zeros and derives scope throughout its Church tuple. Each shift output fits the square of its input. Twenty successors above the sum of the two child codes fit below the original binary node and pay for the constructed spine. The universe clause obtains the code for the actual index plus three from original numeral totality. [Product](Product.v) · [Scope of Church constructors](ChurchScope.v) · [Storage inequalities](ErasureStorage.v) · [Universe clause](Leaves.v)

For a transitivity midpoint, the caller supplies the zero-rank graph on the very same full wire `v`. A midpoint selected solely by `SubjectTags.ready_formula` needs a separate erasure existence or an equality identifying its full input with the zero-rank translation. [Original zero-rank graph](../Untagged.v)

The macOS replay closed all nine assumption reports and checked the full transitive kernel closure. [Verification](verification/README.md)
