# Original changed-binder sites in object EA

The later rule-13 builder consumes this transport theorem and converts the right lambda to the literal parent classifier. [Completed rule-13 packet](../lambda-equality/README.md)

The rule-12 collector takes the original product-equality clause guards. It constructs all four fresh names used by the right-codomain induction, together with their lookup, scope, context, shift and substitution rows. The scheduler can pay 160 tower levels for preparation and 635 for its existing packet assembly, for a total of 795 from the common child carrier. The specialized rule-13 caller uses the same raw construction for an arbitrary lambda body. [Rule 12](../../../../theories/self_consistency/manuscript_step2/binder_construction/ProductSite.v) · [Rule 13](../../../../theories/self_consistency/manuscript_step2/binder_construction/LambdaSite.v)

## Interface delivered to Cicero

`ProductSite.collect` takes arbitrary EA context G, source carrier Q and checker R, destination checker S at W = `iterate 160 Q`, the clause assignment z, two proof-code families pd and pb, and a goal Z. Its three initial premises are

```coq
derives G (model Q R (Succ Q))
derives G (model W S (Succ W))
derives G (values (predicate R (Succ Q))
                  (map (subst_term z) (premises rule_product_equality)))
```

Its fourth argument, the continuation, has exactly this shape, with `rn` denoting `rename_term`.

```coq
forall J f dd X Y K1,
  extends G J f ->
  derives J (RawRows.site (rn f S) (iterate 160 (rn f Q))
     (ProductSite.data (acted f z) (acted f pd) (acted f pb) dd X Y K1)) ->
  derives J (rename_formula f Z)
```

The conclusion is `derives G Z`. The site is a conjunction. Its first projection is `SourceTree.rows v S W` and its second is `PhysicalCut.guards S W (SourceTree.cut_slots v)`, in the extended context and at the renamed parameters. Here v is exactly `RightCodomain.slots n d ds dd D A N a av X Y K b K1 pd pb`. The two ordinary zero-cutoff shifts of A and N give X and Y. The cutoff-one shift of K gives K1. The collector proves that shifting U_b gives U_b, and uses the same K1 in both occurrences. The caller can pass these two projections directly to `RightCodomain.product_endpoint`. [Site representation](../../../../theories/self_consistency/manuscript_step2/binder_construction/RawRows.v) · [Original endpoint](../../../../theories/self_consistency/manuscript_step2/binder_construction/RightCodomain.v)

The original rule-12 assignment, in order, is `d D n ds A N L K a b av bv mv m`. The clause supplies two depths, the context, the scopes of A, N, L and K, both grade numerals, the maximum of av+1 and bv, and the numeral m for its value mv. The collector consumes these actual rows. Names for the new context, lookup of its newest variable, cutoff-one images and deletion identities are produced inside the proof. The raw site is independent of the values of pd and pb. The signed packets remain the source of the three physical proof codes when the endpoint is built. [Exact declaration](../../../../theories/self_consistency/manuscript_step2/binder_construction/ProductSite.v)

Cicero's `BinderSite.collect_sites : ProductRule.collector 160` accepts any existing checker W with `iterate 160 Q ≤ W`. Its adapter uses `ProductSite.copy_site` to deliver the rows at that W. His `BinderSite.original_product_equality k` proves `795 ≤ k -> Assembler.builder k OriginalPackets.original _ ProductRule.shape12`. The integration probe checks these exact Rocq types. [Integration probe](Interface.v) · [Scheduler adapter](../../../../theories/self_consistency/manuscript_step2/source_induction/BinderSite.v)

## Reusable cancellation leaf

For models R at V and S at W, `Recover.construct` proves the following. Every relation in the left column is an original checker row unless otherwise specified.

| Input | Carrier |
|---|---|
| V ≤ W and `ArithmeticRawSubstitutionModelSyntax.target V ≤ W` | EA |
| `Index.at_index W S k w` | W |
| `Scope[n;w]`, `Scope[Succ n;x]`, `Shift[Succ k;t;x]` | V |
| k ≤ n | EA |
| **Output** `Substitute[k;w;x;t]` | **W** |

`at_index` gives a bounded numeral code a with `w = TVar a` and `Natural[a;k]`. Original substitution totality gives an output. A bounded induction over the six original shift clauses identifies it with t. At index k, substitution returns the same variable. At a lambda or product, the original substitution node contains the shift of its operand. `Index.next` reads that shift to prove that the inner operand represents k+1. Both annotated binder fields participate in the induction. [Constructive leaf](../../../../theories/self_consistency/manuscript_step2/binder_construction/Recover.v) · [Adjacent-cutoff induction](../../../../theories/self_consistency/manuscript_step2/binder_construction/Adjacent.v) · [Under-binder index](../../../../theories/self_consistency/manuscript_step2/binder_construction/Index.v)

## Uniform theorem and rule 13

`Sites.construct G q Q R v` takes the input model, `Geometry.depths R Q v`, and `Sites.trees q R Q v`. It derives `SourceTree.result q v (Sites.booked Q)`. The three derivations are Γ ⊢ N : U_a, Γ ⊢ A = N : U_g, and Γ,A ⊢ J. The resulting bounded original proof code proves Γ,N ⊢ J for either t : B or t = u : B, with the same syntax and independent a and g. The ten literal source guards are the two context-depth numerals, Context for Γ, Scope for A and N, the two grade numerals, and Scope for t,u,B in the extended depth. All newly introduced syntax tables, codes and rows are constructed. This theorem still takes the ten ordinary guards when used away from a literal source clause. [Generic constructor](../../../../theories/self_consistency/manuscript_step2/binder_construction/Sites.v) · [Ten input fields](../../../../theories/self_consistency/manuscript_step2/binder_construction/Geometry.v)

`RuleInference.closed q` proves `derives [] (Nat.iter 24 All (inference q (Var 22) (Var 23) Var))`. The matrix is bounded. The source checker height pays 36 levels to collect all five shifts, the extra depth numeral and the serialized context, 14 for the lookup and scope rows, and 96 for a common raw substitution table. This yields 146 levels for the generic site. Adding the verified 601-level tree construction bounds final table capacity by `iterate 747 Q`. The literal rule-12 specialization pays one preceding 14-level pad to form the scope of the codomain's sort from its numeral. [Closed inference and storage price](../../../../theories/self_consistency/manuscript_step2/binder_construction/RuleInference.v)

`LambdaSite.from_packets` takes the original rule-13 guard list, the saved domain and signed body packets at independent carriers ≤ Q, and the original third child Γ,A ⊢ B : U_b. In a caller's checker at W ≥ `iterate 761 Q`, it derives a conjunction of three bounded original tree witnesses

```text
Γ,N ⊢ B : U_b       Γ,N ⊢ u : B       Γ,N ⊢ t = u : B
```

The domain packet supplies the physical codes for Γ ⊢ N : U_a and Γ ⊢ A = N : U_a. The body packet supplies both its right typing and its signed derivation. The third child determines the family grade b appearing in the source rule. This discharges the changed-context premises for the right lambda. A complete rule-13 packet still needs the lambda formation and conversion to the literal parent classifier Π A B. [Exact packet consumer](../../../../theories/self_consistency/manuscript_step2/binder_construction/LambdaSite.v)

## Verification

Rocq 9.2 compiled the 24 binder-construction modules from source in `accept-8nx_e39c` and reported 45 declarations closed under the global context. Independent kernel checks covered the 24 rebuilt modules and 17 additional dependencies. The remaining 3,173 loaded objects matched the prior receipt by hash. The kernel assumption context matched pristine upstream revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. The working revision was `2990dd5527a4f6fad99f72a3fceb97a96f1209bd`. [Fresh acceptance](acceptance.json)

The separate scheduler check in `interface-28odhyq9` typechecked the collector against `ProductRule.collector ProductSite.levels` and the complete rule against `Assembler.builder k OriginalPackets.original _ ProductRule.shape12` for every k ≥ 795. Both declarations were closed. All 3,232 loaded objects were covered, including the 18 newly kernel-checked objects. [Checked statements](checked-statements.txt) · [Scheduler integration](join.json) · [Archive hashes](receipt.json) · [Commands and logs](evidence.tar.gz)

## Replay

With the pinned local switch and the qualified dependencies installed, run from the repository root. The first command prints the fresh acceptance path.

```sh
python3 verification/step2-parallel-continuation/binder-construction/raw-sites/verify.py "$PWD/_build"
python3 verification/step2-parallel-continuation/binder-construction/raw-sites/check_interfaces.py \
  "$acceptance" "$PWD/_build/manuscript-source-induction"
```

Use the printed path for `acceptance`. The second command additionally requires Cicero's compiled SourceInduction libraries. Both drivers create new scratch directories. [Core driver](verify.py) · [Integration driver](check_interfaces.py) · [Dependency load path](../loadpath.json)
