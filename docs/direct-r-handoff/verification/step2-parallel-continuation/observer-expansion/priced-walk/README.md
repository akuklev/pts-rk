# Priced inverse β in original EA

`ObserverExpansionPriced.PricedEndpoint.universal : derives [] PricedEndpoint.sentence` binds 16 coded inputs. The contextual version `PricedEndpoint.construct` works in any EA assumptions `G`. It takes the original checker model `W,R,Succ W`, an original observer over this checker at `V,H`, a cost table at `U,K`, the original row `Substitute[0;u;b;y]`, and the two actual rows below. The lambda annotation `A` is arbitrary. [Allocated theorem](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/priced/PricedEndpoint.v)

```text
Tree(a,E,y,q,d)        wt(Tree,q,d,p,k)
```

EA constructs an observer and a cost table, a bank `ys`, operand witness list `es`, body witness `e`, and a cost `h ≤ 5k+1`. In the same observer and cost table, let `g = pair(ys,pair(CAbstraction(e),es))`. The output contains all five rows below. Scope formation of the original token comes from the actual cost row via `CostFormation.from_weight`. [Joining the two deductions](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/priced/PricedGraft.v)

```text
Context(ys)
Children(a,E,u,ys,es)
Tree(a,cell(E,ys),b,q,e)
Tree(a,E,app(lam(A,b),u),q,g)
wt(Tree,q,g,p,h)
```

With `B = pair(W,pair(V,A))`, the Walk width is `X = WalkCollect.width B`. The receiving observer width is `T = WalkObserver.width V B X`, and its cost-table width is `Y = ScratchPrice.width X k`. The three collected codes are each bounded by `X`. Each allocated table at width `s` is bounded by `capacity(Succ s)`. The proof allocates the Walk internally and returns the other two models for downstream use. These are storage bounds for this single root step. The witness cost depends only on incoming `k`. [Walk totality](../object-walk/README.md) · [Arbitrary incoming cost table](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/priced/ScratchPrice.v)

The mutual induction follows each actual Tree or Children witness, shifts the operand back through nested binders, and records one payment for each selected occurrence. `WalkPaid.operands` derives the domain and the operand list, `WalkInclusion.grows` transports earlier membership to the final bank, and `WalkReplay.body` reconstructs the body with its exact Walk witness. Feynman's `WalkCost.quantitative_at` and `WalkCostGraft.from_walk_at` price the same codes, preserving literal token and mass. [Observer reconstruction](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkObserver.v) · [Quantitative verification](../../../../../../verification/step2-parallel-continuation/observation-cost-walk/README.md) · [Eager-bank counterexample](../demand-cost/README.md) · [Earlier typed inverse receipt](../typed-inverse/README.md)

Run the source-only replay from the repository root with a fresh destination.

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/observer-expansion/priced-walk/replay.py /private/tmp/pts-rk-priced-inverse-fresh
```

The registered Dune target `PricedEndpoint.vo` passed on macOS on 2026-11-30 at 10:07:22 UTC.

The independent macOS cold replay compiled 623 project sources with the Dune cache disabled. All 29 marked assumption reports closed. Recursive Rocq verification checked 823 libraries with the same context summary as the 150-library pristine run. The archive includes the frozen source closure, replay, registered build and raw kernel records. [Receipt](receipt.json) · [Sources and logs](kernel-evidence.tar.gz) · [Kernel context](context.txt)
