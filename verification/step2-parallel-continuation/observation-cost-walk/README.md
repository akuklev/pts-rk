# Priced β-expansion at the actual observer witness

`PairedProbe.from_priced_contractum` starts with an original `Substitute[0;u;b;y]` row and a paired observation of `y`. In funded scratch models it derives an object-EA bounded existential over a witness `d′` and its cost `k′`. The two resulting rows are

```text
private Tree [a; E; app (lam A b) u; q; d′]
cost    Tree [q; d′; p; k′]                  k′ ≤ 5k+1
```

The input and output share the literal result token `q` and its numeric mass `p`. The input observation and cost may come from arbitrarily sized tables. The proof extracts formation of `q` from the cost row. It invokes the original substitution graph, collects the written Walk and joins Boyle’s observer replay to the independent cost replay. [Joint endpoint](PairedProbe.v) · [Source-to-Walk cost theorem](ScratchPrice.v) · [Object-EA cost checker and code bounds](../observation-cost/README.md)

## Cost invariant

For a measured `Tree` or `Children` of cost `k`, start the Walk with any measured accumulator of mass `m` and cost `j`. `WalkCost.quantitative` produces both exact output rows at the graph’s witness codes. The output body costs at most `k`. The output accumulator has mass at most `m+k` and cost at most `j+k`. A selected variable adds its incoming subproof once and stops. An application or a list cons processes the right child first and gives its actual output accumulator to the left child. [Induction](../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkCost.v) · [Accumulator composition](../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkCostJoin.v)

At the empty bank the output counters are body cost `h`, bank mass `l` and bank cost `j′`. The complete expanded proof has exact charge `1 + 2p + l + h + j′`. Each of `p,l,h,j′` is bounded by `k`, giving `5k+1`. The formal statement bounds the numeral returned by a genuine cost row at the literal graft. [Graft proof](../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkCostGraft.v)

## Scratch premises

`PairedProbe.from_priced_contractum` takes three scratch models for the Walk, its output observer and the output cost. A common `B` bounds the original width, the incoming observer width and the lambda annotation. The Walk width `X` covers `WalkCollect.width B`. The output observer covers `WalkObserver.width V B X`. The scratch cost width is `ScratchPrice.width X k`. The cost cap itself depends only on `k`. [Probe signature](PairedProbe.v)

Boyle’s `PricedEndpoint.construct` allocates these tables inside EA. Its caller supplies the raw model, input observer and cost models, the original substitution row and the paired observation of the contractum. The output includes the constructed observer and cost models and the rows for the same written graft. `PricedEndpoint.universal` closes the quantified sentence in the empty context. [Allocated expansion](../../../theories/self_consistency/manuscript_step2/observer_expansion/priced/PricedEndpoint.v)

Goodall’s forward theorem starts with a priced redex and produces a priced contractum with the same `q,p` and cost at most `k²`. At a Tree input the formation and weight bounds give `1 ≤ k`. The two object-EA lemmas in `BetaRate.v` put the expansion and contraction caps under the common `8k²` bound. [Forward theorem](../../../theories/self_consistency/manuscript_step2/observer_substitution/measured/Endpoint.v) · [Forward receipt](../../../docs/direct-r-handoff/verification/step2-parallel-continuation/observer_substitution/measured/result.json) · [Rate lemmas](BetaRate.v)

## Reproduction

Independent fresh macOS and Linux builds checked the same 622 Rocq source files. On each host the ten endpoint assumption reports closed, and the recursive kernel check covered 821 libraries. The context summary matched the 150-library pristine check on both hosts. The macOS archive also preserves separate compile probes of `PricedEndpoint.universal` and the two rate lemmas. [Endpoint types](Probe.v) · [macOS evidence](mac-evidence.tar.gz) · [Linux evidence](linux-evidence.tar.gz) · [Kernel context](context.txt)

Run the source-only replay from the repository root with an empty output location.

```sh
python3 verification/step2-parallel-continuation/observation-cost-walk/replay.py /tmp/pts-walk-cost-fresh
```

On a pinned Linux worker, unpack `sources.tar.gz` into a fresh directory, activate the pinned toolchain, and run `python3 worker.py`. The worker verifies every staged file against its SHA-256 manifest before compiling. [Endpoint probe](Probe.v) · [Staged sources](sources.tar.gz) · [macOS receipt](mac-receipt.json) · [Linux receipt](linux-receipt.json)

The repository driver also built the registered `WalkCostGraft.vo` and `WalkObserver.vo` targets. Its first run reached the 1,200-second timeout (exit 124). The retry reused the isolated cache and exited 0. Both commands, logs, durations and exits are preserved. [Repository build](registered-build.tar.gz)
