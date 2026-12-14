# Object-EA demand-only collection

`WalkCollect.from_original` derives totality of the literal bounded Walk graph, for arbitrary free EA terms, from the original Substitute(k,u,b,y) and the old Tree or Children(a,E,y,q,d). It takes the original model at W,R, its observer at V,H and the Walk model at U,K over the same original R,W. Assume W,V ≤ B and U ≥ I(I(L(B))), where I is 500 iterations of Exp and L is BankSyntax.limit. The Walk table itself has the bounded existence deduction `WalkProgram.build` with ceiling capacity(Succ U). [Deduction](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkCollect.v) · [Eight clauses](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkProgram.v)

Starting from literal empty lists, EA returns ys,es,e ≤ U. The result includes the bank bounds budget(B,0+d,ys), budget(B,0+d,es), the body witness bound e ≤ d², and the actual graph row shown below. The input token can be arbitrary in this theorem. The general `collect` takes an existing accumulator at index i with i+d ≤ B. Both output budgets have index i+d.

```text
Walk[tag](k,b,q,d,empty,empty,ys,es,e)
```

Only a selected variable emits a token and payment, by prepending q and the entire original d. Sort, free variables and empty child lists preserve the bank. A lambda descends into its observed body at k+1. Application and list cons process the right child first, then run the left child on the returned bank. This gives left-to-right final list order and retains repeated occurrences. The mutually recursive deductions unpack the real substitution and observer clauses. [Leaf steps](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkSteps.v) · [Physical joins](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/WalkJoin.v)

The fresh receipt covers graph construction and totality. Observer realization and the object-EA measured cost consequence are separate conclusions. The [earlier receipt](../demand-cost/README.md) proves the eager counterexample, the 5k+1 bound for the native algorithm and the literal EA cost graft.

## Verification

The registered Dune target built successfully. A fresh cache-disabled build and recursive kernel check passed with seven closed declarations and a context byte-identical to pristine. [Receipt](receipt.json) · [Logs, commands and hashes](kernel-evidence.tar.gz) · [Kernel context](context.txt)

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/observer-expansion/object-walk/replay.py /private/tmp/pts-rk-object-walk-fresh
```
