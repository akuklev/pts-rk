# Inverse β observation in manuscript Step 2

The shared contextual root callback checks both β directions at the original cost bound `8k²`. [Callback signature and verification](context-roots/README.md)

The priced inverse now constructs its demand-only bank and both output checking tables in original EA. Any priced contractum expands with the same token and mass at cost at most `5k+1`. [Exact allocated statement and verification](priced-walk/README.md)

The registered Rocq library is `ObserverExpansion`. The coded EA deduction constructs the three requested witnesses for the identity and duplicating bodies. For arbitrary scoped bodies the executable checker's inverse theorem covers all three witnesses and the native cost. The uniform EA deduction now covers arbitrary original bodies at a formed token. [Typed inverse and fresh kernel receipt](typed-inverse/README.md) [Library](../../../../../theories/self_consistency/manuscript_step2/observer_expansion) · [Binder handoff for original rule 13](../binder-construction/README.md)

The eager bank admits unbounded expansion cost even at incoming weight one. The executable demand-only inverse has cost at most 5k+1 on a checked tree of weight k. [Counterexample, exact cost graft and fresh audit](demand-cost/README.md)

The demand-only graph also has a uniform object-EA totality deduction on free original Tree and Children rows at arbitrary cutoff. [Exact statement and fresh receipt](object-walk/README.md)

## What the output contains

Write `Tree(a,E,t,q,d)` for a private observation row and `cell(E,xs)` for the coded environment extension. In `Redex.expanded V H a E A b u q`, EA binds three codes `xs,db,ds ≤ V` and proves all four rows in the same observer.

```text
Context(xs)
Children(a,E,u,xs,ds)
Tree(a,cell(E,xs),b,q,db)
Tree(a,E,app(lam(A,b),u),q,pair(xs,pair(CAbstraction(db),ds)))
```

`Redex.graft` writes the last row with the original observer's lambda and application clauses. `Redex.bounded_output` proves boundedness of the output formula. [Output definition and deductions](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Redex.v)

## Object-EA deductions

**The duplicating body.** `Endpoint.universal : derives [] Endpoint.sentence` universally binds `W,R,V,H,B,a,E,A,j,u,y,q,d`. Assume an original checker at `W,R`, its observer at `V,H`, `V,A,j ≤ B`, the original rows `Natural(j,0)` and `Substitute(0,u,app(var(j),var(j)),y)`, and private `Scope(q)` and `Tree(a,E,y,q,d)`. EA constructs a new observer reading that same original table, and proves `expanded` there. The application domain `s`, function proof `df`, and argument list `ds` come from the input witness. The bank is the list with head `pair(s,q)` and tail `s`, paid by `pair(df,ds)`. EA constructs a new proof list for reading the tail from the bound variable by induction on the arbitrary domain code. [Closed statement](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Endpoint.v) · [Construction from the original row](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Duplicate.v)

For the exact width write `I(t) = ArithmeticTermTowerBounds.iterate 500 t` and `L(t) = Exp(ArithmeticRawExponentBudget.exponent Zero (Add t (numeral 64)) (Succ t))`. The destination width is `I(I(L(I(B))))`. Its observer table is bounded by `ArithmeticFiniteSetActions.capacity (Succ width)`. The three output codes are each bounded by the width. [Price and constructors](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Duplicate.v) · [Numerical envelope](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/BankBounds.v)

**The identity body.** `Identity.sufficient` accepts the original `Substitute(0,u,var(j),y)`, the checked observation at `y`, a formed output token in the receiving observer, and widths `V,A,j ≤ B`, `I(I(B)) ≤ T`. It writes the singleton bank `[q]`, the actual operand proof list `[d]`, and the literal `CVar` body proof. `Identity.necessary` proves that any such expansion implies `Scope(q)` in the receiving observer. [Exact hypotheses and conclusions](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Identity.v)

**Arbitrary banks.** `Bank.universal : derives [] Bank.sentence` takes an observer at width `V ≥ I(L(B))` and `a,E,u ≤ B`. It constructs a formed bank and an operand proof list, each at most `L(B)`. The bank covers every formed `q ≤ B` with a checked operand witness `d ≤ B`. `Membership.receives` shows that this same bank contains every requested member of every formed, paid bank in any source observer of width at most `B` reading the same original table. `Payments.construct` writes a fresh argument proof list for any formed domain whose members can all be observed with the literal variable witness. Both list constructions use bounded induction in EA. The scan can include unused tokens. Its proved resource is an arithmetic storage bound. [Scan](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Bank.v) · [Membership and coverage](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Membership.v) · [Proof-list induction](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Payments.v)

**Recursive inputs for arbitrary coded nodes.** `Traversal.sites` takes an original `Substitute(k,u,node(l,r),y)` and a checked `Tree(a,E,y,q,d)`. For a lambda it produces the two child substitutions, the actual `Shift(0,u,w)`, and a child observation at `cell(E,xs)` with witness `j < d`. Its body substitution is at `k+1` with operand `w`. For an application it recovers both same-cutoff substitutions, the checked domain, function observation and operand `Children`, with both proof codes strictly below `d`. The two blocks are bounded by the incoming original and observer widths, respectively. The typed inverse now consumes these sites. Its binder invariant retracts the identical operand witness through the original shift before asking the bank for membership. [Recursive interface](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/Traversal.v)

## Why token formation is an input

`RawBoundary.counterexample : derives [] RawBoundary.actual` constructs both finite tables, the original identity substitution, and an accepted observation of the closed operand `λ(U₀).U₀` in the empty environment. Its raw result token is `pair(0,0)`. The observer's lambda clause permits `0` as the domain code here because the body observes a sort and ignores the new entry. The domain-formation clauses reject `0`. Any collected identity body would read that token back from a formed bank, where every member is formed. `RawBoundary.denied_at` rules out that expansion at **every** receiving observer width over the same original table. This gives a closed counterexample to a general interface requiring only a raw `Tree` row. The native `token` datatype enforces this restriction. For the manuscript probe, `TokenFlow.ground` constructs `Scope(ground)` whenever the literal call fits. `TokenFlow.lambda` propagates formation to both parts of an observed arrow at the incoming width. `TokenFlow.application` constructs formation of the function's complete arrow at any receiving width at least `I(V)`. `Membership.formed_member` supplies token formation for each demanded argument. [Formation along recursive sites](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/TokenFlow.v) [Counterexample and width-independent rejection](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/RawBoundary.v)

## Arbitrary scoped terms in the executable checker

`OriginalChecked.collect_original` takes an actual original `computes Substitute [0;enc u;enc b;enc y]` and a successful observation of the decoded `y` at cost `k`. It proves that `y` is the encoding of `subst b u` and supplies a bank `xs`, body proof `db`, argument list `ds`, and costs `h,j`. The three successful checks are the body at `E,xs`, the operand against `xs`, and the expanded redex with exactly those codes. The proved inequalities are

```text
h + j ≤ 2k
code_size(db) + 3 mass(q) ≤ 6h
code_size(ds) ≤ 1 + 6j
mass(q) + (mass(arrow(xs,q)) + h) + j ≤ 6k + 1.
```

These statements are native Rocq theorems for arbitrary scope, body, operand and environment. The bound `6k+1` is on the executable observation cost. [Original-row theorem](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/OriginalChecked.v) · [Checker-level witness extraction](../../../../../theories/self_consistency/manuscript_step2/observer_expansion/CollectChecked.v)

## Verification

Run from the repository root with a fresh output directory.

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/observer-expansion/replay.py /private/tmp/pts-rk-observer-expansion-fresh
```

The registered Dune targets passed on macOS. The fresh isolated run on revision `2990dd55` compiled 249 project sources plus its audit module with Rocq 9.2.0, built without a Dune cache, and obtained 23 closed assumption reports. Recursive `rocq check -o` accepted 449 candidate libraries. Its context summary matched the 150-library pristine check byte for byte, including the existing standard-library functional extensionality entry. The receipt records the exact commands, exits, timings, source and object hashes. The compressed archive includes raw logs and the assumption audit. An early replay misread a multiline import while staging sources. The final replay handles that syntax. [Receipt](receipt.json) · [Kernel and build logs](kernel-evidence.tar.gz) · [Pristine context comparison](context.txt)
