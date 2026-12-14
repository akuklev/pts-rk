# Separation counterexample and strengthened selection

At score 2, the ten fields of `SeparationTest.OrdinalRows.tuple 2` pass the original physical checker. On the exact same table R derives extensionality, the two-variable hierarchy and each ordinal axiom through 2. R also derives the negation of the literal twice-generalized separation axiom with base variable 0 and predicate `Eq (Var 0) (Var 2)`. Its two original generalizations and both Hw checkers accept under TH and THFinite. The row at score 2 is a concrete admissible input. Choosing base 2 and parameter 1 asks for the singleton of 1, but every membership column containing 1 also contains 0. The independent probe additionally checks underivability of the corresponding admission-to-truth implication in R and the actual Hw axiom-enumeration index. No selection-minimality premise or conclusion is used in this counterexample. [Exact seed and original checkers](OrdinalProbe.v)

The strengthened choice has 18 fields. From its actual stop, the probe opens a common tuple and obtains the physical compiler gates, slice validator, and all standard width bounds from the tuple. Both the relation compiler and the assignment encoder consume these deductions. Uniqueness holds for every coordinate. Hierarchy at the new stop compiles as an empty-context R deduction with only the stop as its object-language antecedent. The finite constructors also build the composed relation at every standard width, a standard slice table with the same first five algebra fields, and the implication and atomic gates. [Selected tuple and consumers](ChosenProbe.v) · [Finite constructors](AlgebraProbe.v)

Rocq checked all 403 loaded libraries directly. Of these, 368 matched the previous core by object digest. The supplement has 31 new source units and three independent probes, with 59 production and 12 probe closure reports. The full assumption inventory matches the core's 150-library pristine baseline. The source and evidence archives passed member-by-member readback. [Receipt](receipt.json) · [Source archive](sources.tar.gz) · [Commands and kernel logs](evidence.tar.gz) · [Predecessor](../receipt.json)

From the repository root, replay against the restored optional core using its stored ordered load paths. Choose fresh output and receipt destinations.

```sh
d=docs/direct-r-handoff/verification/step3-finite-selection
python3 -B "$d/supplement/delta.py" "$d" \
  d4e54c50a1286b5af20f8bc38e630b85116f5668d77463939b9c311bd75f294a \
  "$d/supplement/freeze.json" FRESH_WORK FRESH_RECEIPT \
  "$d/supplement/OrdinalProbe.v" "$d/supplement/AlgebraProbe.v" "$d/supplement/ChosenProbe.v"
```
