# Concrete shared Hw targets for the PTS checker sentence

| Portable artifact | Native formula | Root ID | Distinct rows | Expanded term and formula occurrences | Gzip bytes |
|---|---|---:|---:|---:|---:|
| [Zero-margin H](NAT0.dag.gz) | `full_nat_translation 0 HWFormulaC.encoded_C` | 305755 | 305,756 | 32,235,717,722 | 974,570 |
| [DoubleS EA](DoubleS.dag.gz) | `ea_double_superexp_translation HWFormulaC.encoded_C` | 303214 | 303,215 | 9,946,330,788 | 961,453 |

Each file contains the complete shared syntax for its target, with concrete de Bruijn indices and no external template references. Both roots need zero outer variables. The H table has 150 distinct term rows, all variables. The EA table has 195 term rows, including a nullary symbol and unary and binary function applications. The source plan and these two formulas are distinct artifacts. [Checked source plan](../README.md)

## Exact reference

The producer reads the pinned source `cts1` file, memoizing each source row at its argument environment. It instantiates the size audit's fourteen native template roots. Under a template binder it retains bound indices and shifts substituted free slots by the binder depth. Every source universal introduces the original interpretation's domain at the newly bound variable. The resulting tables store primitive term and formula constructors in child-before-parent order. [Producer](emit.py) · [Independent template and size audit](../../size/CHECKS.md)

A separate computation starts at the actual `ArithmeticCheckerArithmetization.A` and the two outer binders. Rocq proves that this fold gives exactly the two native formulas named above. Its extraction uses original Hw `full_nat_translation O` and `ea_double_superexp_translation` on all 379 distinct concrete source atoms, and the original domain formula at every universal. It resolves each constructor against the decompressed table by exact key equality. It can only return an existing row ID. Both computations returned the declared root and visited every row. Swapping the outer implication's domain and consequent in the lookup table caused rejection for each artifact. [Kernel theorems](Target.v) · [Native comparison](check.ml) · [Acceptance receipt](receipt.json)

A separate structural pass checked chronological references, child types, the TH or TEA signature, and de Bruijn scope. It reproduced every shared census field for the input and both translations, including native formula-code bit lengths of 243,903,160,053 for H and 81,945,013,453 for DoubleS. The measured expansions stayed in shared form throughout. The serialized-byte link is an executable check on the saved files. The kernel proves the fold's equations against Hw's original translations. A proof about gzip decoding or these literal bytes inside Rocq would require a formal reader. The artifacts supply target syntax; Hilbert or MM0 derivations require proof lines separately. [Structural check](crosscheck.py)

The bounded acceptance finished in 31.3 seconds. All 10 stages exited zero. The recursive kernel check covered 298 libraries, both target theorems printed closed assumptions, and the whole-context footer matched the native audit’s pristine footer. [Check output](checks.log)

## Reading a table

Decompress with `gzip -dc`. Each ASCII line introduces one node at the next zero-based ID. Symbol numbers and indices are decimal naturals. References point to earlier IDs of the indicated sort. The final line selects the formula root.

```text
var index                 fn0 symbol
fn1 symbol term           fn2 symbol term term
eq term term              rel1 symbol term
rel2 symbol term term     rel3 symbol term term term
imp formula formula       not formula
all formula
root NAT0 id              # or root DoubleS id
```

The alternatives above illustrate single-line records. The actual tables contain no comments. For `proof-lines/FormulaTable.v`, construct the term rows once, use atoms as `Leaf`, and map `imp`, `not` and `all` to `ImpIds`, `NotId` and `AllId` with each formula ID increased by one for Rocq's positive IDs. [Formula table](../../proof-lines/FormulaTable.v)

The structural anchor hashes an ASCII constructor record ending in LF. Keep numeric symbol/index fields in decimal and replace each child ID with the child's lowercase 64-digit SHA-256, separating fields by single spaces. This gives the same root anchor across topological numberings.

| Target | Structural root SHA-256 | Decompressed file SHA-256 |
|---|---|---|
| H | `adc6c4a531c142d67b0487b7dcba645ab14b0a86a39c044cf36c6d4d915e61df` | `de54bdb6f84d27271444f3c966237f9505716b70e09e5ff1d0275ea22b68af33` |
| DoubleS | `66ab87f67424d308116a5bd10af7942798894f3455aca789c9415ec3e7ccf36c` | `6ee20c221641cc211da8c3384ef2884b0c7f9442fa93af275842816eb92fd73f` |

## Replay

From the repository root, with the pinned PTS toolchain, restored Hw workspace and the accepted `native-transfer/fresh-2` objects available, supply a fresh scratch directory. The driver regenerates the tables, compares them to the two saved gzip payloads, checks their native roots, and recursively checks both Rocq roots. Each stage has a 90-second limit within a 240-second overall limit. [Driver](accept.py) · [Native build provenance](../../native-transfer/README.md)

```sh
evidence=docs/direct-r-handoff/verification/hw-transfer-2026-11-30/sharing/translated
python3 -B "$evidence/accept.py" "$PWD/_build/hw-nov30/translated-replay"
```
