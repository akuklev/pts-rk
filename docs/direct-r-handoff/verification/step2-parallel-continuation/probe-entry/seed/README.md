# Closed Bottom typing to an open round bank

`From ManuscriptSeedEntry Require Slot.` The entry constructs the eight-field initial bank consumed by round propagation. All bounds below are object-EA deductions in the caller's context `G`. Write `it k z` for `ArithmeticTermTowerBounds.iterate k z`.

## Inputs and literal output

`Entry.at_width` takes a common bound `z` on five independently supplied widths. It requires the following checked data.

- At raw width `W0` and six-rule width `V0`, the original raw and six models and `ClosedProbe.closed V0 H0 c s`. This types the literal closed term `s` at Bottom, with certificate `c` and grade one.
- At raw width `W`, cap width `V` and label width `L`, the three models and four rows collected by `SeedAllocation.source`. These are `Scope[0;s]`, `Scope[0;h]`, `DegreeCaps.cap V D s h c0 c0`, and `CertificateLabels.row L K c h`. The two raw tables can be different.

The conclusion is `derives G (OpenState.packet (it 1290 z) c s h c0)`. This is a bounded eight-witness formula. `OpenState.use` opens the witnesses as a round bank `a`, with `Bank.small` at that bound and with the following deductions under the usual formula renaming.

- `Bank.models a` gives a raw model, a six-rule model over that raw table, a label model, and a cap model over the same raw table. All four widths and all four table codes are bounded.
- `Bank.evidence (OpenState.params c0) a (ProbeApplication.certificate c s) (ap s fresh) (ap h fresh) c0` gives the open six-rule typing, the matching physical label on the same certificate, and the cap at head and peak `c0`. The parameters are depth one, the two probe telescopes, type `fresh`, grade zero, and head bound `c0`.
- The receiver's raw table contains both `Scope[1;ap s fresh]` and `Scope[1;ap h fresh]`.

`Entry.construct` takes the same models and rows with arbitrary widths, and chooses `z = V0 + (W0 + (W + (V + L)))`. If each width is at most a supplied `x`, `Entry.total_height` bounds this variant by `it 1298 x`.

## Allocation and physical digit

The construction first copies the closed six-rule row into a six-rule table of width `z` over its original raw model. `ProbeAllocation.from_typing` allocates an intermediate raw table at `it 1024 (z + W0)` and receiving raw and six tables at `it 256` of that width. `ClosedProbe.at_receiver` supplies the actual typing at the fresh variable. `SeedAllocation.at_probe` builds the matching cap and label tables at the receiver width. `Join.finish` puts these deductions over the identical two applications and certificate into the bank.

`Slot.widths` and `Slot.storage` cover the promoted table, intermediate table, and all four receiving tables. For every allocated width `t` up to the receiver, both `t` and `ArithmeticFiniteSetActions.capacity (Succ t)` are at most `it 1290 z` when `W0 ≤ z`.

`Slot.at_digit` takes a supplied tower segment with digits `(i,z)` and `(i + RoundSlot.rate,v)` and a proof that the second index is within its height. It turns the constructed packet into `OpenState.packet v c s h c0`. The rate is the existing `2^11 = 2048`. The encoded certificate, raw scope rows and witnesses can be reused at this first propagation digit.

## Verification

The registered target is
`bash tools/check-rocq-dev.sh theories/self_consistency/manuscript_step2/probe_entry/seed/entry/Slot.vo`.
[The receipt](receipt.json) records the fresh assumption probes, recursive kernel coverage, pinned comparison and evidence hashes. [The evidence archive](kernel-evidence.tar.gz) includes the exact printed signatures, probe source, command lines, process exits and times, kernel logs, context comparison, project source/object inventory and the registered build record. The kernel used the registered dependency objects. The two original seed and telescope checks are recorded alongside the combined entry in the archive.
