# Separation on the selected 18-field diagram

Sealed on 3 December 2026 at 01:20:32 UTC. The 22 frozen units and two independent probe files compiled with 42 production and 10 probe closure reports. Rocq checked all 421 loaded libraries directly. Of these, 392 matched objects in the previous supplement. The kernel assumption inventory matched the 150-library pristine baseline byte for byte. Separate readback verified all 26 source archive members, all 34 evidence archive members, and all 421 loaded object digests. Receipt SHA-256 is `3b6f4e7b3546c4ebb98a816f80af4f72c87693bfae2a3d4948748ef8df34c657`. [Receipt](receipt.json) · [Sources](sources.tar.gz) · [Evidence](evidence.tar.gz) · [Predecessor](../supplement/receipt.json)

For any selected tuple, `Algebraic.Separation.valid` realizes the original Hw formula `Theories.separation_formula a p` whenever `a` is an H-language term. It accepts arbitrary `p`. Its conclusion covers every receiving world and every fresh named environment whose values belong to the selected domain. The independent family probe puts arbitrarily many distinct free indices in the predicate and independently varies the number of hierarchy applications in the bounding term. The selected report supplies the graph laws, slice rows, and room used by the deduction. [Public probe](Public.v) · [Frozen source list](freeze.json)

The concrete certificate consists of the singleton separation axiom on `Var 0` with predicate `Eq (Var 0) (Var 2)`, followed by `Gen 0` and `Gen 1`. Its lifted predicate compares variables 0 and 3 inside the two separation binders. The probe checks the literal list with `Hilbert.check`, checks its encoded HFinite packet, and independently derives its translation under the augmented stop through `Endpoint.from_lines`. The axiom obligation reduces to that single separation line. For arbitrary accepted certificates the obligation ranges over axiom lines actually in the list and matched by the axiom oracle. Generalization and modus ponens use the checked line history. [Literal three-line replay](Public.v) · [Earlier counterexample on a ten-field admitted diagram](../supplement/OrdinalProbe.v)

`Endpoint.column` constructs the separation column for a scoped query, admitted parameters and an admitted base on the same selected bank. A separate probe recovers equality to a parameter in the membership biconditional. On sufficiently late split structures, `Domain.exercised` uses explicit metatheoretic double-negation elimination to establish the augmented stop and the selected hierarchy sentence together with failure of the old hierarchy translation. [Column probe](ColumnProbe.v) · [Split probe](Public.v)

The evidence archive records the ordered load paths, compiler exits, recursive kernel log and closure digests. The source archive includes both probes and the verifier. To replay from the repository root with the pinned predecessor objects present, use fresh work and receipt destinations.

```sh
d=docs/direct-r-handoff/verification/step3-finite-selection
python3 -B "$d/supplement/delta.py" "$d/supplement" \
  b86a27f588acb835f1ed89f567e6d8898278ada3158f0288ba510476ff191913 \
  "$d/selected-separation/freeze.json" FRESH_WORK FRESH_RECEIPT \
  "$d/selected-separation/ColumnProbe.v" "$d/selected-separation/Public.v"
```
