# Source-funded receipts for returning β children

`BetaSupply.FundedSite.from_original` proves the original public
`PassSingle.result true M (LogWidth.wide (PublicWidth.base v) (Succ i)) d D X Y T`
for the following contracting family. The original parent is an application
`f u`. Its children can both change. The physical pass observes
`f ↦ λ(U₀).U_b` and `u ↦ U_k`, and its substitution yields the actual `Y`.
The application's displayed product is `Π(U₀).U₀`. Both original checker
grades for the cut are the code `nc 0` and value zero. The caller's
classifier `T` and the conversion path from the principal classifier
remain arbitrary. [Theorem](../../../../../../theories/self_consistency/manuscript_step2/public_beta/supply/FundedSite.v)

In addition to the original site, application packet, successor depth,
projected operator, operand and product, physical observations, and usual
strict-child induction, the theorem uses one raw original
`Tree[c; tj d D (app f u) T]` in a model of radius `K ≤ iterate 164 v`.
It builds all four stored cut inputs from this parent. Each costs
`Seed.pad (iterate 29 K) ≤ iterate 43 K ≤ iterate 207 v`.
The parent proof code can have any last rule. [Four stored judgments](../../../../../../theories/self_consistency/manuscript_step2/public_beta/supply/Forest.v)

| Returned judgment | Source of the receipt |
| --- | --- |
| `D ⊢ U₀ : U₀` | Context well-formedness from the original application and the domain scope from the returning lambda |
| `D,U₀ ⊢ U₀ : U₀` | The original extension rule applied to the freshly built domain judgment and actual successor depth |
| `D,U₀ ⊢ U_b : U₀` | Original scope of the observed lambda body, its decoded grade and the extended context |
| `D ⊢ U_k : U₀` | Original scope of the observed operand, its decoded grade and the parent context |

A source proof at radius `K` bounds the old depth and both application
children. Each sum of depth and child code fits `iterate 2 K`. Reexecuting
the physical pass there yields the output scope and a bound of
`iterate 28 K` on depth plus output. Cross-table functionality identifies
that output with the public observation, including the normal shortcut.
The successor-depth code fits `iterate 29 K` by recovering its original
`Natural` row at its decoded value. The original scope and context guards,
sort rules, extension rule and four projection bits then fit in a single
14-level pad. [Reexecution proof](../../../../../../theories/self_consistency/manuscript_step2/public_beta/supply/Replay.v) · [Register and rule proofs](../../../../../../theories/self_consistency/manuscript_step2/public_beta/supply/Guards.v)

For an arbitrary open body and dependent family with selected domain `U₀`,
`BetaSupply.AtSite.sort_operand` constructs the fourth receipt from the
parent at the slightly larger allowance `K ≤ iterate 165 v`. It consumes the
three previously priced domain, family and body receipts. The result is
again both projected judgments at the actual adjacent slot.
[Operand construction](../../../../../../theories/self_consistency/manuscript_step2/public_beta/supply/Operand.v) · [Dependent site](../../../../../../theories/self_consistency/manuscript_step2/public_beta/supply/AtSite.v)

## Nonaligned returning family in the original checker

For every well-formed context and every rank `k`, let
`δᵢ = (λ(_:U₀).Uᵢ) U₀`, `B(x) = Π(y:x).x` and
`g = λ(x:U₀).λ(y:x).y`. The old operator `(λ(_:U₀).g) U₀` is typed at
`Π(x:δ₀).B(x)`. The returned annotation is literally `U₀`. The operand
returns from `δₖ` to `Uₖ`. The original checker accepts the source,
the contractum `λ(y:Uₖ).y`, and the signed edge, all at the old instantiated
classifier `B(δₖ)`. The proof also checks the greedy results and proves
the two instantiated classifiers syntactically distinct. A second checked
family realizes the two sort returns used by the object-EA construction,
with independently quantified body and operand ranks. [Original proof trees](../../../../../../theories/self_consistency/manuscript_step2/public_beta/supply/Returning.v)

## Open supply

The public strict-child callback supplies a projected judgment in its fixed
destination model. The source-funded theorem still requires an affordable
parent proof for the **current** application. For subsequent returns, the
induction must retain such a proof or reconstruct the needed typing at the
smaller radius. For arbitrary returned lambda bodies, source replay gives
scope and code bounds. Typing the body in the selected extended context and
at the selected family remains open. A nonaligned declaration also needs a
typed domain comparison. The checked signed-lookup theorem consumes such a
comparison to repair an affected variable at the public deadline. The
nonaligned proof trees above exercise this case at the original checker
level; the general object-EA construction remains open. [Signed lookup](../../../../../../theories/self_consistency/manuscript_step2/public_lookup/PublicRepair.v)

A literal child in the source-funded induction already carries a raw
`Tree` row for its original judgment. When that judgment is the application
and the row's model satisfies the displayed bound, it is exactly the
`parent` used here. The price of its proof code alone does not give a price
for the model containing the row. [Literal child interface](../../../../../../theories/self_consistency/manuscript_step2/source_induction/LiteralChildren.v)

## Linux verification

Run `bash replay-linux.sh` in this directory. The driver verifies the
source hashes before staging. The acceptance script compiles all seven
modules in a fresh worker directory, prints the public declarations and
assumptions, and kernel-checks the new objects. It compares the hashes of
imported objects against the previous public β receipt and directly checks
any newly encountered imports. The script also checks every loaded library
digest against its consumers and compares the final kernel context with
the pinned pristine report. [Replay](replay-linux.sh) · [Acceptance script](audit.py) · [Source hashes](sources.sha256)

The fresh l2hab run closed all 10 declaration reports. Its
final kernel invocation directly checked 92 libraries. SHA-256
matches to the preceding checked inventory covered the remaining
4,481 of 4,573 loaded libraries. The
kernel context matched the pinned pristine summary, which lists dependent
functional extensionality. The worker returned at 2026-11-30T05:47:27Z
and retrieval completed at 2026-11-30T05:47:29Z. [Receipt](receipt.json) ·
[Kernel logs, source and object inventory, declarations and commands](linux-evidence.tar.gz) ·
[Development checks](development.json)
