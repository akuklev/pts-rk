# A dependent product after a changed declaration

At the next public checker slot, `PassProduct.DependentTop.at_site` derives both original projected judgments

```text
D ⊢ Π (x : Uₖ). x : T
D ⊢ (Π (x : A). B) = (Π (x : Uₖ). x) : T
```

Here `T` is the caller's original classifier. The input is the ordinary changed `PassCallee.site` for the displayed product shapes. Its `PassNodes.origin` selects the original product rule with key `(4, [d,D,A,B,a₀,k])`. The remaining premise is the strict-child callback used by the 29 November product branch. Both conclusions belong to the same projected checker at `LogWidth.wide (PublicWidth.base v) (Succ i)`. The grade code `k` is arbitrary. [Public theorem](src/PassProduct/DependentTop.v) · [Earlier product receipt](../../step2-terminal-row-2026-11-28/pass-product-linux.json)

The site supplies the physical product view and the origin supplies the matching original clause. Opening its twelve registers identifies the fiber grade with the last field in its key. Each callback receives an actual child observation, its original projected typing, and a proof that the child is strictly smaller than the source product. The domain child returns the typing of `Uₖ`. This pays for the projected context extension. The fiber child returns its signed comparison under the original declaration. [Selected grade](src/PassProduct/SelectedGrade.v) · [Physical observations](src/PassProduct/ObservedChildren.v)

The repair derives `D,Uₖ ⊢ var 0 : Uₖ` under the changed declaration. It reconstructs the original raw context, the code of `D`, the shift of `Uₖ` to itself, the zero lookup, and the strict variable-index test. Rules 1 and 3 construct the projected extension and variable typing. Rules 4 and 12 then recover the product typing and signed equality at the principal classifier. Replaying the existing conversion path for each judgment gives `T` in that same slot. [Fiber repair](src/PassProduct/TopFiber.v) · [Product assembly and conversion replay](src/PassProduct/DependentTop.v)

For each natural rank `k`, an accepted original proof has domain `(λ z : U₀. Uₖ) U₀` and fiber `(λ y : Uₖ. y) x`. The original variable typing of `x` uses a typed beta conversion under the old declaration. Both children change in one greedy pass, yielding precisely the displayed output. This witness establishes original checker acceptance and greedy computation. The projected EA theorem consumes the actual site and its strict-child induction hypothesis. [Accepted witness](src/PassProduct/BothChange.v)

The unrestricted changed-binder obligation still needs to type an arbitrary returned fiber under its new declaration. Public Step 2 coverage remains 13/16. The production theories and central handoff were outside this scratch change. The working base was uncommitted `main` at `2990dd5527a4f6fad99f72a3fceb97a96f1209bd`.

## Linux verification

Rocq 9.2 on `l2hab` rebuilt all eight sources with OCaml 4.14.2. The six new declaration reports and eight supporting reports were closed. The final kernel run checked 96 libraries directly and matched the remaining 4,441 loaded libraries by SHA-256 against previously checked objects. All dependency digests agreed. Both kernel runs reproduced the pristine context summary, whose sole listed axiom is the inherited dependent functional extensionality axiom. The two kernel runs took 136.832 and 156.015 seconds. All fresh stages exited 0. The run started at 03:58:06 UTC, finished at 04:08:09 UTC and its evidence was retrieved at 04:08:14 UTC on 30 November. This was a focused dependency audit. [Machine receipt](receipt.json) · [Commands, kernel and assumption logs, source hashes and coverage](linux-evidence.tar.gz)

## Replay

From this directory, run the following with access to the pinned 29 November worker caches.

```sh
bash verify-linux.sh
```

The driver creates fresh local and remote scratch directories. It compiles the five new proof modules and three existing support modules, then checks the fresh objects against the kernel and compares the context summary with the pinned pristine run. It checks every loaded object's dependency digests and checks each inherited object's hash against the previous kernel inventories. The development archive preserves the bounded edit/check attempts, including the three failed iterations and their source hashes. [Exact development commands and exits](development.json) · [Development logs and superseded source versions](development.tar.gz)
