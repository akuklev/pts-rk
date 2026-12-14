# Marked degree pass in object EA

`ManuscriptArithmeticPass` runs one degree on the two raw codes emitted by
`ManuscriptArithmeticDecoration.SubjectTags.row`. In that row the last two
fields are the full subject and labels, in that order. Use those same terms
as `s,h` in the pass. Both require original checker `Scope [n;_]` rows at
the same depth. An arithmetic source-elaboration proof can supply these.

## Interface

| Declaration | Deduction |
| --- | --- |
| `DegreeProgram.exists_table` | Bounded existence of the finite pass table `H` at width `V`, relative to the original checker table `U` at width `W`. |
| `DegreeProgram.pass V H d s h x y c` | Row with degree, input subject and labels, output subject and labels, and number of contractions. |
| `TowerExecution.run` | From one ordinary tower segment, the two input scopes and the source, service and pass models, constructs both scoped outputs and the count in the service window. |
| `TotalPass.pass_exists` | From the background models, numeric room and two input scope facts, constructs a bounded output packet. `Packets.open_packet` exposes the pass row, both output scope facts at the original depth, and the count bound. |
| `PassFunction.pass_unique` | Two rows with identical degree and inputs in the same table have equal output subjects, labels and counts. It requires the pass and original service models. |
| `PassCost.contraction_bound` | Every pass row satisfies `c ≤ s`, including rows supplied independently of the existence proof. Here `s` is the original numeric full-tree code. |

The closed deductions are `TowerExecution.uniform`, `TotalPass.uniform`, `PassFunction.uniform` and
`PassCost.uniform`. Each has type `derives [] sentence` for its module's
sentence. `BetaRows.uniform` is the separate closed deduction for the two
raw substitutions.

## Evaluation and cost

The 36 clauses use two opcodes within the pass table. A `Tree` row recurses
into a matched lambda body or the two children of a matched application.
It preserves lambda domains, including grades carried in the label tree.
A `Children` row then inspects the **processed** operator pair. A marked
lambda carries `SubjectTags.grades a b`. Two original `Natural` rows decode
its grades, and an original `Maximum` row computes the maximum of the
successor of the first grade and the second grade. On equality with the
requested degree, two original `Substitute [Zero;argument;body;output]`
rows compute the subject and label contracta. Other scoped head shapes and
unequal degrees reconstruct the application.

The count follows the recurrence in `PassBounds.steps`. A leaf costs zero,
a lambda passes on its body count, and an application adds the operator
and operand counts and the zero-or-one root contraction. The separately
defined native constructor/word charge `PassMachine.work` includes shifting,
copying and traversal. Internalizing that charge or proving an adequacy
theorem against native execution would require additional deductions.

## Numeric room

`PassInduction.setup` takes, in order, the pass width and table, service
width and table, source width and table, degree, common ceiling, digit
ledger, digit width, and last stage. `TotalPass.background` fixes these
models, bounds the degree by the source width, bounds the source width and
last stage by the ceiling, and requires `PassFunding.schedule`.

To apply `pass_exists`, choose a stage `i` with `s + 1 ≤ i ≤ height`.
Supply its workspace digit `A`, an original model `Y` at width `A`, bounds
on `A,Y` by the ceiling, and both source scope rows. EA constructs all
intermediate models itself. The output packet bounds its three witnesses
by `A`.

The schedule is a formula about numbers and digits. Each successor digit
must fund the previous digit, the substitution carrier, scope transport,
instruction storage and the recursive model capacity. `PassFunding.pay_layer`
gives a sufficient explicit choice. If the previous digit is `B`, its
substitution width can be `Workspace.middle B` and the new digit can be any
`A ≥ Workspace.next B` meeting the outer storage bounds. These are fixed
terms for a single layer. The pass can obtain the whole ledger from an ordinary tower using
`TowerFunding.construct` and `TowerExecution.run`.

## Tower-funded execution

Write `m` for the number of pass stages, `M` for the tower's digit bound and
`j` for the starting index. The input to `TowerExecution.run` consists of
`TowerFunding.room p z start` and `TowerExecution.inputs p n s h`. Their
numerical requirements include:

- The tower reaches `j + 354*m`, and the digit at `j` covers the seed width.
- The original service width covers `M`, and the pass width covers
  `Workspace.price M`. The common ceiling covers `M`, `capacity (Succ M)`,
  the seed width and `m`.
- The degree fits the seed width, and `Succ s ≤ m` for the numeric full input code `s`.

The stride 354 is the checked syntactic height of `Workspace.next (Var 0)`
for the project's elementary-expression bound. Bounded finite collection
constructs the ledger from digits at indices `j + 354*i`, through `i = m`
inclusive. Its code is bounded by `2^((M+1)*(m+1))`. EA constructs the final
width's original model, executes the pass and transfers the output scopes to
the caller's service model. The input pair can be taken directly from the
scope conjunct of the source strand's `PassScopePacket.fields`.

At input number `p` the doubled cut supplies height `floor(p/2)`. For a pass at
starting index `j` on current numeric subject code `s`, this construction
would require `j + 354*(s+1) ≤ floor(p/2)`. No deduction here establishes
that inequality for the successive expanded subjects. The fixed-window
endpoint takes the degree and both input scopes at width `w` and returns
the original service model, the literal pass row and both output scopes.
When the current tower digit covers `w`, `RoundBudget.tables` bounds
the numeric table cap by 1,024 further tower levels. `RoundRun.construct`
iterates with spacing 2,048 and retains the actual row and scopes for
each degree. Its premises include funding the initial width at the
base digit, `base + 2048*length ≤ height`, and
`low + length ≤ Succ width`. [Endpoint](fixed/Endpoint.v),
[fixed-width Linux receipt](fixed/verification/linux-receipt.json),
[round budget](rounds/RoundBudget.v) and [degree run](rounds/RoundRun.v).

The complete typed pass supplies positive preservation and the funded firing
service on these round tables. The same induction returns a signed forward
equation and a typing key at the incoming certificate's allowance.
[Public declarations](preservation/outer/completion/Endpoint.v) ·
[Proof and interfaces](preservation/outer/README.md)

## Verification

From the repository root, with the pinned development dependency cache, run

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/rocq-dev-step2-receiving" \
  bash tools/check-rocq-dev.sh \
    theories/self_consistency/manuscript_step2/arithmetic_pass/TowerExecution.vo \
    theories/self_consistency/manuscript_step2/arithmetic_pass/PassFunction.vo \
    theories/self_consistency/manuscript_step2/arithmetic_pass/PassCost.vo
python3 theories/self_consistency/manuscript_step2/arithmetic_pass/verify.py \
  "$PWD/_build/marked-pass-audit-fresh"
```

The second command requires a fresh output directory. It recompiles
`SubjectTags` and all 22 top-level pass modules, checks the public declarations,
runs recursive `rocq check -o`, and compares with a fresh pristine
`PTSrk.Ranks` build. The receipt records the source and object hashes,
commands, versions, exits and log hashes.

The November 30 acceptance checked 1,937 libraries with Rocq 9.2. All
18 declaration reports were closed. The recursive kernel context matched
pristine commit `723cf2ec61c737ae82ba33d2e7db44f650122b0e`, including
its dependent functional extensionality axiom. The three-target Dune build
also exited zero. [Receipt](verification/receipt.json) · [Logs](verification/logs.tar.gz)

The tower-funded extension checked 1,940 libraries and all 26 declaration
reports were closed. The recursive context matched the same pristine commit.
[Receipt](verification/tower/receipt.json) · [Logs](verification/tower/logs.tar.gz)
