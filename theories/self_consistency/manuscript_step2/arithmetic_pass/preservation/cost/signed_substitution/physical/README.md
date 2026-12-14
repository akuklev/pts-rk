# Signed substitution at the processed conversion

`Processed.conversion` starts in the actual pass receivers at raw width 1280 and six-rule width 1536. Its input includes the typed occurrence of `CConversion[A;T;child;d]` in the processed operator, both old classifier erasures, a scoped erased operand, and the two actual erased substitutions at any cutoff `k ≤ n`. The old application fits the incoming digit `v`, and the processed operator carries its ordinary ticket against the old application's operator proof. The conclusion constructs a changed signed proof in prescribed receiving tables. Throughout this directory a width of `j` means `iterate j v`. [Processed](Processed.v)

| Quantity | Levels above the incoming digit |
| --- | ---: |
| Processed operator and its physical conversion | 1312 |
| Local bound on `(n+1)+d` and the erased operand | 1314 |
| Compact source six table width | 1350 |
| Common original substitution machine width bound | 1473 |
| Output witness bound and chosen raw receiver width | 1771 |
| Chosen six receiver width, also sufficient for the label table | 2027 |
| Upper bound on each receiver table code | 2033 |
| Pass slot | 2048 |

`ConversionRead.signed` opens the typed physical occurrence and uses erasure functionality to identify both actual endpoints of its fourth field. The operator price comes from the two nested physical fields and the original application ticket. The operand Scope row pays for its depth and number. In particular, there is no input assumption that the processed signed key fits the incoming digit. [Conversion readback](ConversionRead.v) · [Pass prices](PassPrice.v)

`Recovery.copy` reconstructs both Tree and Context at their identical proof number and endpoints. Under a binder the strictly smaller child pays for the depth increase. At transitivity the child induction pays for the shared midpoint. At contraction the proof recovers the actual raw substitution and the two syntax constructors of the redex. If the old raw receiver fits the new one, the proof transfers its raw facts directly. For a larger old receiver, a receiver 153 levels above the local physical bound suffices for field-based recovery. The new six receiver needs 36 further levels above the new raw width. [Recovery](Recovery.v) · [Physical cases](PhysicalCases.v) · [Receiver conditions](Envelope.v)

`LocalWindow.from_rows` allocates one compact source pair and one substitution machine inside object EA and writes the changed proof in the caller's prescribed pair. The two actual endpoint substitutions can come from independent original tables of arbitrary width. All signed and contextual recursion uses the same widths. `Readback.receipt` puts the new key, its signed row, and its price in the established receipt format. `Readback.write` combines it with the rewritten paired child and the two new classifier erasures at the enlarged receiver. [Local window](LocalWindow.v) · [Fixed prices](WalkRoom.v) · [Receipt and typed installation](Readback.v)

## The original receivers

The unchanged `Receiver.at_receiver` asks for its source six width to fit `v`. Every actual row address is strictly greater than each field. `DepthExample.receiver` constructs a signed reflexivity at depth `v+1` on the literal zero sort in the processed receiver and refutes its identical row in every table of width at most `v`. This exhibits the obstruction for accepted signed rows. Reachability of that depth along a particular pass tape would require a separate argument. [Strict address bound](PassPrice.v) · [Accepted example](DepthExample.v)

For `(n+1)+d ≤ B`, `SmallReceiver.at_receiver` recovers the source pair internally and invokes the original receiver when `iterate 189 B ≤ v` and the erased operand fits `v`. It returns the original witness bound of 1120 levels. The broader `Processed.canonical` works at the same original destination widths 1280/1536 for `B ≤ iterate 670 v` and operand at most `iterate 823 v`. [Original receiver composition](SmallReceiver.v) · [Canonical local window](Processed.v)

## Consumer boundary

The general site can consume the signed result at the 1771/2027 pair in the same slot. The caller supplies the rewritten paired child, the two target classifier erasures, and the typed conversion's ordinary raw fields at that receiver. Reuse at an enclosing positive hit still requires the consumer's common original-key ticket or a compatible structural rewrite trace. The local height bound 1771 by itself does not imply the existing 1312-level ticket. If the consumer fixes the original 1280/1536 pair at every join, the remaining obligation is to derive the smaller local field bounds or to transport the broader result back with that ticket. [Typed installation](Readback.v) · [Pass ticket](../../Composition.v)

[Verification](verification/README.md)
