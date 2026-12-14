# Opening a funded cut or weakening request

`Visit.from_ready` consumes the original setup, geometry, `CutState.ready Frame.rel` and `Original.data`. It selects the physical tape, a 19-field register environment, and a decoded depth in the EA deduction. The continuation receives all 19 field bounds, the trace and syntax at the old and requested labels, and the destination `Natural[w2;m]` and `Context[m;w3]` rows. The initially selected cut builds the fresh tape with `Root.at_anchor`. Existing cut and weakening requests open their recorded tape. [Visit.v](Visit.v)

`Visit.at_label` also consumes the physical equality from the inspected rule label to the ready request. Its continuation receives syntax at that rule's literal label under the same renaming. Tape payment for a downstream child can use `Payment.tape` with its scheduled width and physical crossing count. [Live.v](Live.v) · [Visit.v](Visit.v)

The private receiving objects are in `_build/dec2-funded-visit`. [Verification receipt](verification/receipt.json)
