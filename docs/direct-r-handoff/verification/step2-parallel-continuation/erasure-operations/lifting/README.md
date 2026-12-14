# Fixed-width erasure donors

The substitution callback is `ManuscriptErasureLiftingClient.Provider.concrete : ManuscriptErasureSubstitute.Donor.provider (Eq Zero Zero) (Provider.resources Var)`. Its resources are the existing substitution frame together with `Rebase.ceiling (Add (e 1) (e 3)) ≤ e 6`. Here `e 1` is the body six-rule width, `e 3` the source raw width, and `e 6` the donor digit. It returns the exact `Donor.next` using the actual body Code, incoming donor, and raw shift of the full operand. All successive binders reuse these widths. [Callback source](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/client/Provider.v)

For an arbitrary cutoff, `ManuscriptErasureLifting.Occurrence.direct` takes a funded basis and an object-EA count `d ≤ scopes z`. Its bounded answer contains both actual offset rows at cutoff `k` and count `d`, and the paid six-rule `Code[n+d;u;v]` for the lifted operand and erasure. Both endpoint codes lie below or at `offsets z`. `Occurrence.at_full` preserves a particular full endpoint supplied in an actual offset row. `Repeated.commute` proves the Code at both supplied endpoints. These statements use the original `ArithmeticOffsetShiftProgram.fact`, totality, zero identity and adjacent-count coherence. [Arbitrary count](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/Repeated.v) · [Witness construction](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/Occurrence.v)

`Schedule.basis_from_code` starts with only a genuine incoming Code, the source models, and `k ≤ n` in any supplied array of receiving models at its specified widths. Over `z` bounding the incoming widths, these widths occupy stages 256, 320, 384 and 640. The auxiliary one-step comparison uses stage 1472, with its table code bounded by stage 1480. These are fixed heights for the entire bounded amount induction. [Schedule](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/Schedule.v)

## Allocated endpoint

`Endpoint.construct G V H W R n k t y d` takes the original raw model, its six-rule model, `k ≤ n`, and `Code[n;t;y]`. For every symbolic amount `d` it derives `Endpoint.result ((V+W)+d) n k t y d`. At a caller-selected bound `z`, `Endpoint.at_budget` instead takes `V,W ≤ z` and `d ≤ iterate 256 z`. The entire result is bounded by `BoundedPacket.result_bounded`. [Allocated theorem](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/Endpoint.v) · [Boundedness](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/BoundedPacket.v)

The six table witnesses are the scope original, offset original, relative offset graph, adjacency original, receiving original, and receiving six-rule table. Each table code is at most `iterate 648 z`. The result retains their common basis and writes the following additional witnesses, where `O = iterate 320 z` and `U = iterate 640 z`.

```
∃ u ≤ O,  Offset[k;d;t;u] ∧
∃ v ≤ O,  Offset[k;d;y;v] ∧ Code_U[n+d;u;v] ∧ Storage.paid u v
```

`ModelBank.with_basis` opens the six tables once. Each further count below or equal to `iterate 256 z` can use the same bank through `Occurrence.direct`. In particular, counts bounded by the incoming six width require only `z = V+W`. The 1472 and 1480 inequalities above price the one-step comparison receiver and its table code. [Table allocation](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/ModelBank.v)

## Substitution frame

`Funding.funded` pays the callback's entire extra guard at digit `iterate 32 z` when `V,W ≤ z`. `Seed.from_substitution` derives `Donor.live` for the original operand from its actual Code and full Substitute row in the funded frame. `Provider.concrete` supplies each successor. The returned erased endpoint lies within the original fixed digit, with its genuine Shift in the base table, Scope in the seed table, and Code in the destination six-rule table. [Seed](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/client/Seed.v) · [Digit bound](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/client/Funding.v)

`Slots.resources` discharges every numerical guard of the substitution frame from `V,W ≤ z` and its actual raw and six-rule models. The stages are 32 for the digit, 288 for the seed, 384 for answers, 640 for the base, 896 for scopes, 936 for shifts, 1192 for the final raw checker and 1448 for the final six-rule checker. `Slots.table_codes` pays capacity through stage 1456. These figures concern the donor callback and the frame; the generic substitution induction and its integration are owned by the substitution library. [Frame deductions](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/client/Slots.v)

The signed one-step cold acceptance is archived independently. [Signed Shift receipt](../../probe-entry/signed-shift/README.md)

## Reading the count at a source site

`Sites.from_cutoff` reads `d ≤ X` from the actual raw row `Substitute[j+d;u;b;v]` at width `X`. `Sites.from_depth` reads it from the actual six-rule row `Code[n+d;b;v]`. Both return the entire allocated donor packet over any fixed `z` bounding the source widths and `X`. Their proofs use the first field of the actual checker call. [Source-site deductions](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/lifting/Sites.v)

## Ramanujan's agreement join

The registered `ManuscriptFixedSubstitute.Provider.advance` calls `ManuscriptErasureLifting.Donor.enter` on the actual zero-cutoff shift of the operand when the body traversal crosses a binder. The outer substitution cutoff advances through `Donor.next`. Its `Endpoint.construct` provides a single numeral `j` with both `Substitute[0;w;a;j]` and `Code[n;y;j]` at the β site. `ManuscriptErasedCutAgreement.Agreement.agrees : ErasedCut.agrees` supplies these rows to `ErasedCut.from_witness` together with the other two actual outputs, `Substitute[0;w;a;l]` and `Code[n;y;r]`. Original substitution functionality gives `l = j`, and erasure functionality gives `j = r`. [Binder provider](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/fixed/Provider.v) · [Agreement proof](../../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/handoff/Agreement.v) · [Common-witness theorem](../../../../../../theories/self_consistency/manuscript_step2/source_coherence/equations/ErasedCut.v)

## Local verification

Rocq 9.2 compiled all 20 registered sources in an isolated overlay. All 25 fresh named assumption reports closed. The recursive VM kernel checked 2,285 libraries, including 2,083 project source/object pairs. Its full context matched the 150-library pristine Ranks run. Supplemental kernel checks covered the two final client modules, the source-site module and their probes over the same frozen dependency objects. The evidence records the exact commands, timings, source and object hashes, and the recovered scratch timeout. [Receipt](receipt.json) · [Full proof types and reports](assumptions.log) · [Client reports](client-assumptions.log) · [Source-site reports](site-assumptions.log) · [Kernel evidence](kernel-evidence.tar.gz)

The shared Dune cache already contained Ramanujan’s fixed substitution endpoint and agreement join, accepted by registered run `run.vJLkuV`. One incremental command in that same cache completed the erasure Shift existence target and the remaining lifting targets. An independent probe over the registered objects closed six assumption reports on the donor, substitution, agreement and Shift existence. [Registered commands and join](registered-join.json)
