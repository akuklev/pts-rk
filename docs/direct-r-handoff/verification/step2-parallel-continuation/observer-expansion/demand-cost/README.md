# Cost of inverse observation substitution

For a checked original substitution and native observation of weight k, `DemandCost.from_original` computes the demand-only bank, reconstructed body proof and operand proof list. It supplies literal cost-table rows for the outputs at any width covering the computed reserve. Body cost h and operand-list cost j are each at most k. The expanded witness costs at most 5k+1, hence at most 8k² for a tree. The native algorithm visits the body at the observed sites and copies the whole incoming witness at each selected variable. Its list order is head before tail. [Executable walk](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/DemandWalk.v) · [Coded bridge](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/DemandCost.v)

`CostGraft.exact_weight` installs the expanded witness in the actual EA cost table. If p is the result mass, m the bank mass, h the body weight and j the operand-list weight, its weight is 1+2p+m+h+j. [Exact constructor](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/CostGraft.v)

## Eager counterexample

Fix the ignored operand λ_.U₀ and a cost-one sort observation. A paid eager bank xs gives expansion cost exactly 4+2·sum_mass(xs)+length(xs). For every n the token with n ground arguments and ground result can be paid by this same operand. Sufficient width forces this token into every covering bank and gives cost at least 2n+9. The demand-only empty bank gives exactly 4. Thus a bound depending only on incoming cost cannot hold uniformly in the eager coverage width. `EagerCover.forces` constructs the corresponding Maximum row in EA from the coverage premise and an affordable formed domain. [Exact costs and obstruction](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/EagerBank.v) · [EA forcing deduction](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/EagerCover.v)

The six-module audit rebuilt 239 project sources with Dune caching disabled. Eight declarations gave closed assumption reports. Recursive kernel checking accepted 439 libraries and reproduced the pristine 150-library context. The registered Dune targets built successfully. The cost bound in this receipt uses native inputs and their quotation. [Receipt](receipt.json) · [Raw logs and commands](kernel-evidence.tar.gz) · [Context](context.txt)

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/observer-expansion/demand-cost/replay.py /private/tmp/pts-rk-observer-cost-fresh
```
