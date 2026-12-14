# Cost charged to a physical application

For the original application key `c = Hit.whole a g A T f u p q`, write `w(k) = Composition.weight B k`. Object EA proves

```
C * (w(p) + w(q) + 1) + O ≤ w(c)
```

for all object terms `C,O ≤ 2^512`. `Allowance.universal` closes the eleven variables and both comparisons in a single EA sentence. `Allowance.full` sets both constants to 65,536. `Allowance.conversion` uses multiplier 256 and offset 1,024.

The bound comes from the actual list encoding. The two certificate numbers occupy slots six and seven. The next two enclosing pairs pay for adding their weights and one unit. The seven-field suffix beginning at slot one holds at least `2^512` by repeated squaring from the empty-list tag. The first field and the application tag supply the outer pairs for multiplication and the additive offset. `Margin.absorb` retains the stronger bounds given by the actual suffix and field values.

`Margin.two_slots` and `Margin.one_slot` give the parent ticket when an output is at most `Q(h)` and the height `h` fits this charge. The one-slot form selects the operator or the operand. `Allowance.input` prices each literal child key at its own weight. Applying these lemmas to a converted hit requires an independent bound on the height of the chosen output certificate.

The [verification receipt](verification/receipt.json) records the source hashes, nine assumption reports, and scoped kernel check.
