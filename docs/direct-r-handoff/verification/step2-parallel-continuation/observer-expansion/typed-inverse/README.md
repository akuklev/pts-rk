# Typed inverse substitution under arbitrary binders

`TypedEndpoint.universal : derives [] TypedEndpoint.sentence` binds W, R, V, H, a, E, A, b, u, y, q and d. Its five premises are the original checker at W,R, its observer at V,H, the original Substitute(0,u,b,y), Tree(a,E,y,q,d) and Scope(q) in H. It constructs a bounded destination observer reading the same R, with witnesses xs,db,ds for all four rows below. [Closed deduction](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/TypedEndpoint.v)

```text
Context(xs)
Children(a,E,u,xs,ds)
Tree(a,cell(E,xs),b,q,db)
Tree(a,E,app(lam(A,b),u),q,pair(xs,pair(CAbstraction(db),ds)))
```

`TypedBank.from_contractum` accepts a supplied destination T,K, with W,V,A ≤ B and TypedBank.width(V,B) ≤ T. In this interface Scope(q) can come from K. The allocating endpoint takes B = pair(W,pair(V,A)). Write L(B) = BankSyntax.limit(B), I(x) = iterate 500 x and P = I(L(B)). The exact width is pair(ShiftResources.ceiling(Tables(0,0,V,0,0,0,P)), I(I(P))). The new table code is bounded by capacity(Succ width). The internal scan bounds each of xs and ds by L(B). The rebuilt body witness db is bounded by d². These bounds concern arithmetized codes. [Bank and price](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/TypedBank.v)

`TypedInverse.collect` works at any cutoff k. It takes ready(P), the actual old Tree or Children on y at q,d, the original Substitute(k,u,b,y), the established environment and bank invariant, and destination Scope(q) or Context(q), respectively. The result is a bounded existential of e ≤ d² carrying the same opcode on b at the destination environment, q and e. The induction uses strict witness components in both branches. At a lambda the actual Shift(0,u,w) and Boyle’s PullShift.same_table re-establish the selected bank obligation at k+1 in the two extended environments. At applications and list cons both child proofs are assembled inside EA. [Joint induction](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/TypedInverse.v) · [Binder invariant](../../../../../../theories/self_consistency/manuscript_step2/observer_expansion/BankBinder.v)

The published bank scans all token codes through B. Its coverage can force payments for unused operand observations. The endpoint establishes existence of a typed expansion. A structural cost for repeated contextual transport requires accounting for the written bank and payments.

## Verification

Fresh cache-disabled Rocq compilation, assumption coverage and kernel checks passed at uncommitted revision `2990dd55`. The candidate kernel checked 797 libraries against the 150-library pristine context, with 35 closed declaration reports. The registered Dune target also built with exit 0. Replay from the repository root with the following command and a fresh output path. [Receipt](receipt.json) · [Commands, logs and source hashes](kernel-evidence.tar.gz) · [Kernel context](context.txt)

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/observer-expansion/typed-inverse/replay.py /private/tmp/pts-rk-typed-inverse-fresh
```
