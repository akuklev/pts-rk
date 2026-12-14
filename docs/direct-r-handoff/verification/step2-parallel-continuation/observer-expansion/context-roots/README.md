# Both root β directions for the physical contextual walk

Import `Roots` from `ObserverExpansionRoots`. Its public deduction accepts either direction of the same original substitution. Boyle's callback uses `true` for expansion and `false` for contraction. Write `r = app(lam(A,b),u)`. The public argument order is

```text
Roots.both G W R V H U K X O Y J z N dir a E A b u y q d p k
           raw oldobs oldcost destobs destcost obsroom costroom fits cut input cap
```

| Input | Exact obligation |
| --- | --- |
| `raw` | Original checker model `W,R,Succ W` |
| `oldobs, oldcost` | `ObservationProgram.model V R (Succ W) H` and `CostProgram.model U K` |
| `destobs, destcost` | `ObservationProgram.model X R (Succ W) O` and `CostProgram.model Y J` |
| `obsroom, costroom` | `Scratch.observer z N ≤ X` and `Scratch.costs N ≤ Y` |
| `fits` | Each of `Succ W, a, E, r, y` is at most `z` |
| `cut` | Original checker row `Substitute[0;u;b;y]` at `R,Succ W` |
| `input` | `accepted V H U K true a E (TraceActions.choose dir r y) q d p k` |
| `cap` | `k ≤ N` |

The conclusion is `derives G (BoundedPair.result X O Y J true a E (TraceActions.choose dir y r) q p k)`. In EA it binds a witness `d′ ≤ Y` and cost `h ≤ Y`, gives `h ≤ 8k²`, and proves the actual private Tree row and the actual weight row in the receiver at the same `d′`. The output preserves the literal selector, environment, token and mass. Both room premises are reflexive at the two standard scratch widths. All model, row and inequality premises are object-EA deductions in `G`. [Public theorem](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/roots/Roots.v) · [BoundedPair.result](../../../../../../theories/self_consistency/manuscript_step2/costed_context/BoundedPair.v)

Expansion uses `PricedEndpoint.construct`. Its input weight row gives `1 ≤ p ≤ k`, so the actual charge bounded by `5k+1` fits `8k²`. Contraction uses `ObserverForwardCost.Endpoint.construct` with its `k²` bound. Each direction opens its own EA-allocated tables. `RootReceive.copy` invokes `AcceptedWindow.copy` at `price N` and carries both literal rows into the common receiver. [Price deductions and transfer](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/roots/RootReceive.v) · [Table elimination](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/roots/RootTables.v) · [Priced inverse](../priced-walk/README.md) · [Priced forward](../../observer_substitution/measured/result.json)

Boyle’s consumer instantiates the callback as `Checked.roots dir : Root.action dir`. Its `Checked.transform` handles each written step in either direction for Tree and Children. `Checked.contextual_action` supplies the Tree action at the two fixed widths requested by the terminal service. [Contextual consumer](../../../../../../theories/self_consistency/manuscript_step2/observer_substitution/context_walk/Checked.v)

Run from the repository root. The standalone replay first builds the priced inverse from source. To extend an existing source-only priced-walk replay, pass its directory with `--base`. The root replay verifies the inherited source and object hashes, stages the additional sources, and recursively checks the entire root closure.

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/observer-expansion/context-roots/replay.py /private/tmp/pts-rk-context-roots-fresh
```

The registered Dune target `Roots.vo` passed on macOS on 2026-11-30 at 10:15:39 UTC.

The parent Linux audit verified the composed stopped-typing contradiction. It explicitly marked `Roots.both` and `Checked.contextual_action` among its six closed reports. All 741 project sources used by this contextual replay match the Linux source archive by SHA-256. The Linux kernel recursively checked 942 libraries and produced the same context summary as the 150-library pristine run. [Hash comparison](linux-crosscheck.json) · [Linux receipt](../../terminal-separation/linux.json) · [Exact Linux snapshot](../../terminal-separation/sources.tar.gz)

Boyle independently rebuilt the contextual consumer on macOS. The 14 marked declarations closed and the recursive kernel checked 941 libraries against the same pristine context. [Independent consumer receipt](../../observer_substitution/context-walk/result.json)

The callback and consumer audit on macOS covered 741 project sources. It extended the 623-source cold inverse build with 118 freshly compiled sources, verified the inherited source and object hashes, and recursively checked the whole closure. All 17 marked declarations closed. The 941-library candidate and 150-library pristine kernel checks produced identical context summaries. The archive contains the 118 additional sources, the exact callback signatures, proof reports, invocation records, hashes and raw kernel logs. The priced inverse archive supplies the other 623 sources. [Callback receipt](receipt.json) · [Additional sources and kernel evidence](kernel-evidence.tar.gz) · [Context](context.txt) · [Cold inverse evidence](../priced-walk/kernel-evidence.tar.gz)
