# Empty ordinal from the selected carrier

`Endpoint.empty_R` derives the closed classifier for the literal Hw sentence `Ex (Theories.numeral 0)` in functional Robinson R. `Endpoint.empty_PTS` gives a term of original `PTSrk.Typing.typ` at `sentence_translation` of that same classifier in the empty context. Both take zero arguments. `Endpoint.separation_R` and `separation_PTS` give the corresponding results for `Separation.claim`, the universally closed base-H separation instance with predicate `z ≠ z`. [Endpoint.v](Endpoint.v)

The classifier selects on `Selector.finite_branch`. On that branch it asserts the existence of a single boundary `g` and a single capacity `b` with `Selector.level g b`. Their quantifiers enclose the entire translation. Every Hw quantifier ranges over the same strict segment `x < b`, using the project's primitive order and inequality. `Boundary.level_from_good` obtains the level witness from the actual boundary. For any such witness, `Capacity.nonempty` gives `1 ≤ b`. Comparing `b` with zero by R5 and eliminating the `b ≤ 0` case by R4 gives `0 < b`. No external height or selected standard numeral is supplied. [Carrier.v](Carrier.v) · [Boundary.v](../Uniform/Readback/Boundary.v)

On the other branch the classifier asserts successor closure and relativizes every quantifier to `Selector.good`. `Boundary.unless_stopped` derives closure from the negative selector, and `Standard.all_standard` supplies `Good(0)`. Equality compares the representatives. Membership has the guard `x < y` on each branch. This gives the entire negative membership row at representative zero, including for nonstandard R inputs. For external finite codes, `Deduction.native_zero_row` checks the same row for the actual Ackermann membership relation. [Presentation.v](Presentation.v) · [Deduction.v](Deduction.v)

**Partial atomic presentation.** The default completion uses strict order itself as membership; for example it accepts `0 < 2` while bit 0 of code 2 is clear. Only the guard and the empty row are used here. `Endpoint.empty_any` and `separation_any` allow independent arbitrary formulas behind the guard, arbitrary function values on nonvariable terms, and arbitrary remaining relation rows. Their types impose no laws on those choices. Representing the other finite membership bits and operations, or providing a general Henkin membership graph on the cut, requires further work.

**Source deduction.** In base H, `Admission.zero_in_H` uses separation and equality to derive the Hw sentence. `Admission.zero_checked` supplies existence of an accepted Hilbert certificate. In R, `Deduction.separate` produces the corresponding separation witness at code zero. `Deduction.from_separation` opens that witness and carries it through the two quantifiers of the empty-ordinal formula. `Endpoint.base_H_to_R` pairs the actual H deduction and certificate existence with the R deduction. [Admission.v](../UniformTest/Admission.v) · [Deduction.v](Deduction.v)

## Private replay

Run from the repository root with the restored Hw source and accepted `combined-fixed-0` cache. The output directory must be fresh.

```sh
python3 theories/self_consistency/hw_transfer/UniformEmpty/replay.py _build/step3-uniform-empty/replay-02
```

The driver checks source and cache pins, rebuilds with one compiler job, recursively checks all named targets, and compares the assumption context with the pinned pristine context. The output includes each command, exit, compiler log, and the final library and assumption counts. [Replay driver](replay.py) · [Pins](pins.json)

The sealed run compiled 30 fresh modules, checked 317 libraries recursively and produced 69 closed assumption reports, including all ten for this pilot. The kernel exited 0 and its assumption context matched pristine byte for byte. [Receipt](receipt.json) · [Compiler and kernel evidence](../../../../docs/direct-r-handoff/verification/step3-uniform-test/uniform-empty/evidence.tar.gz)
