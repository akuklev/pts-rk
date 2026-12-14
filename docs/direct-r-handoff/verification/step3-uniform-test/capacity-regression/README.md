# A positive false carrier in the capacity-only certificate

For every arity and context, `CapacityRegression.Cycle.wrong_positive_level` derives the actual functional R formula `Selector.level (numeral 4) (numeral 4)`. It also proves `4 < FiniteCodes.tower 5`. This regression applies to the historical `Uniform.Certificates` source with SHA-256 `409d4b936f35a41ab3bebbe6412a38909b1ef06f7bbf7783e4d1a291f6918f39`. It includes positivity, the height/carrier bound, and the admitted-order guards. [R proof and certificate sources](sources.tar.gz)

At height 4, the selected carrier is 4 and its proposed last rank is 2. At indices 0 through 4 the rank table returns 0, 1, 2, 4, 2. The power table returns 1, 2, 4 at indices 0, 1, 2 and returns 2 at index 4. The power recurrence runs only up to the proposed last rank. The rank recurrence can consequently reach 4 and then use the unchecked power value to return to 2. The proof encodes both graphs using the real divisibility-table constructor and checks both functionality formulas. [Kernel receipt](receipt.json)

The independent kernel covered 226 libraries, including 9 direct checks, with the same footer as the 150-library pristine baseline. The source and evidence archives passed member-by-member readback. [Commands and logs](evidence.tar.gz)
