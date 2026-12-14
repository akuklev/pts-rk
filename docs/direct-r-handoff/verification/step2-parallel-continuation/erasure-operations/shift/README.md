# Six-rule erasure under insertion

The source row is the three-field `Code[n;t;a]` in the six-rule checker. The insertion is a real original `Shift[k;t;t′]` with `k ≤ n`.

`Allocated.at_receiver G V H W R z U P T L n k t a t′` takes those two rows, their original models, `V,W ≤ z`, an original receiving model `U,P` and a receiving six-rule model `T,L` over it. Both receiving widths must cover `Carrier.receiver z`. It proves the bounded EA formula

```
∃ a′ ≤ a·a,  P.Shift[k;a;a′] ∧ L.Code[Succ n;t′;a′].
```

`Existence.construct G V H W R n k t a t′` also allocates both models. It takes the original models, cutoff test and two source rows. Its bounded output retains both receiving table codes and models, followed by the same written witness. It chooses `z = V + W`.

The common receiver is `iterate 832 z`. At that width each table fits within `iterate 840 z`. The number 832 bounds the number of exponent iterations in the width expression. The witness bound uses the actual erased payload `a`.

`Induction.walk` consumes two shift rows in the intermediate table and writes the exact new `Code` row in the receiver. The five bounded locals are the depth, the old erasure, the insertion cutoff and both shifted output terms. Child calls decrease on the full old subject. Sort and variable retain their numerical witnesses. Application transports both children. Abstraction transports its written annotation and body and reconstructs the dummy annotation on the erasure.

For a tagged product, `Plan.offers` obtains six shifts. Four belong to the full domain, full family, erased domain and erased family. The other two act on the stored lifted fields of `erase_pi`. `Square.complete` fills the missing zero-cutoff edge of each square using original shift totality and commutation. In the family square the unlifted term is the actual `lam dummy b`. `Rebuild.graphs` constructs the complete tagged product and Church tuple shifts, including the protected selector variable under the tuple binder.

Ramanujan’s `ManuscriptErasureScope.Scope.scope` constructs erased-output scope from each accepted source row. `ManuscriptProbeDepth.DomainScope.scope` constructs its input scope. `DigitRoom.room` pays the literal digit cap in seven exponent stages by symbolic numeral exponentiation.

The registered library is `ManuscriptErasureShift`. [Receiver theorem](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/shift/Allocated.v) · [Allocated models](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/shift/Existence.v) · [Physical induction](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/shift/Induction.v).

The direct compiler check covered all 14 registered modules. The receiver and full allocator both printed `Closed under the global context`. [Source and object hashes](compiled.json).
