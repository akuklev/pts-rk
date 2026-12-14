# Retained abstraction induction step

`Step.from_packet` opens a physical `intro_lam` deletion packet at any cutoff. It returns a bounded existential over the key that occurs in both the six-rule typing row and the label row. If the entering operand key and three output wires fit `Q(d)`, the old abstraction proof fits `Q(h)`, and the two installation registers cover `Q(d+64h)`, the selected parent key fits `Q(d+64h)`. Here `Q` is `Double.ceiling`.

`Step.from_view` starts with Boyle’s already opened `View.data`. Its `Step.trained` continuation receives the actual child proof `a 8` and the weakened operand proof `t 8` through the child request. The continuation must select a typing and label pair for that child in the named receiver. It gets `Credit.funded` for the large-bank clock and a separate numerical predecessor `j` satisfying `h = Succ j`. Its tight price is `Q((d+1)+64j)`. The comparison and both child workspace bounds are proved by `Step.next`.

`Step.charge` uses the 17-level abstraction shell and the 63 levels available between successive tight prices. `Parent.write` installs the selected key in both actual parent rows. The caller supplies the recursive selection at the body. The separate chain and structural inductions can use this step with their own child selection.

The single-job incremental receipt includes source and object hashes, compiler arguments, and six closed assumption reports. [Receipt](verification/receipt.json)
