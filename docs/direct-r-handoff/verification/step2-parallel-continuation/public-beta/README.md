# Typed β contractum at the next public checker slot

`PublicBeta.Site.at_site` proves both original projected judgments at a contracting application whose returned lambda annotation matches the selected domain. If the site observes subject `X`, returns `Y`, and has caller classifier `T`, its conclusion is

```coq
derives G (PassSingle.result true M
  (LogWidth.wide (PublicWidth.base v) (Succ i)) d D X Y T)
```

This is an object-EA deduction of both `D ⊢ Y : T` and the signed `D ⊢ X = Y : T` in the same original checker. It allows an arbitrary open body and a dependent family. The site, its origin, the application packet, the two child observations and the worker's physical substitution are actual inputs. The origin supplies the conversion path from the application's principal result `C` to `T`. [Site theorem](../../../../../theories/self_consistency/manuscript_step2/public_beta/Site.v)

## Remaining premise

For returned operator `λ A.t`, returned operand `x` and family `B`, the theorem uses four original stored judgments. Each may use its own raw and projected tables.

| Source judgment | Role in the cut |
| --- | --- |
| `D ⊢ A : U_ac` | Formation of the actual declaration |
| `D,A ⊢ B : U_bc` | Formation of the actual open family |
| `D,A ⊢ t : B` | Returned body before substitution |
| `D ⊢ x : A` | Returned operand |

A common upper bound `Q ≤ iterate 207 v` on their storage prices suffices. The decoded grades `av,bv` and successor depth are carried by original `Natural` rows. The application packet supplies the original substitution `B[u] = C` for the old operand `u`. The original operator typing uses `Π A.B` and its supplied product classifier `U_h`. The two strict-child calls use that product classifier and the domain classifier `U_ac`. [Stored-row interface](../../../../../theories/self_consistency/manuscript_step2/public_beta/Stored.v) · [Strict-child use](../../../../../theories/self_consistency/manuscript_step2/public_beta/Site.v)

The open public obligation is to obtain suitably priced receipts for arbitrary returning children from the original site and its induction data, or construct the cut directly within the adjacent checker. The strict-child callback supplies ordinary projected rows at the next slot. That interface alone gives no proof of the four smaller storage bounds. A returned annotation that differs from the selected declaration also requires its alignment evidence. General public Step 2 remains open at 13 of 16 rules.

## Construction

1. `FourRows.recover` extracts the stored judgments' code bounds. It recovers the actual two depths and both grade codes from the public model, the context and family scopes from the original packet, and the body and operand scopes from the rebuilt redex. It constructs all nine raw guards and retrieves the four original projected child rows in the padded source checker. The pad costs at most 14 tower levels. [Guard reconstruction](../../../../../theories/self_consistency/manuscript_step2/public_beta/FourRows.v)
2. `ObservedBody.both` regenerates the four-child forest, uses the original structural substitution proof, and identifies the two generated substitutions with their observations by cross-model functionality. The body observation can come from the physical pass and the family observation from a separate model. The deduction obtains both `Y : Z` and `Z : U_bc` for the actual `Z = B[x]`. [Cut on the two observed outputs](../../../../../theories/self_consistency/manuscript_step2/public_beta/ObservedBody.v)
3. The original reifier and substitution allocator cost at most 310 additional levels. Thus a ready input packet of radius at most `iterate 221 v` fits the base of the prescribed checker. Recovering the packet from four stored judgments gives the sufficient 207-level allowance above. `Adjacent.public` eliminates the family instance in EA and uses the existing formed-family comparison at grade `bc` to type `Y : C` and derive the signed β edge. [Adjacent checker proof](../../../../../theories/self_consistency/manuscript_step2/public_beta/Adjacent.v)
4. `Site.principal` obtains the rebuilt redex's price and scope from the two physical child observations. It combines the typed β result with original application congruence and transitivity. `Site.at_site` then replays the origin's conversion path for both conclusions. The physical raw substitution has exactly the worker table and carrier carried by `ArithmeticTypedSourceParallelContractum.shared v q`. [Original site and conversion replay](../../../../../theories/self_consistency/manuscript_step2/public_beta/Site.v)

## Linux replay

Run `bash replay-linux.sh` from this directory with access to the pinned 29 November l2hab worker cache. The driver makes fresh directories on both hosts, verifies the exact source digests, compiles seven unchanged support modules and the five public β modules, and checks the resulting objects against the original dependency inventories. The support archive contains the two returned-formation sources and five retained-cut sources used by the port. The original relative library names are preserved. [Driver](replay-linux.sh) · [Audit](audit.py) · [Input hashes](sources.sha256) · [Support sources](support.tar.gz)
The fresh run on l2hab used Rocq 9.2 and OCaml 4.14.2. All seven new theorem reports and twelve support reports closed. The final kernel invocation checked 109 libraries directly. SHA-256 matches to earlier kernel-checked inventories covered the remaining 4,457 of the 4,566 loaded libraries, and every direct import digest agreed. Both kernel context summaries matched the pinned pristine report, which lists dependent functional extensionality. The run launched at 05:10:52 UTC, the worker command returned at 05:15:08 UTC, and retrieval finished at 05:15:14 UTC on 30 November 2026. [Machine receipt](receipt.json) · [Commands, object coverage, declaration types and kernel logs](linux-evidence.tar.gz) · [Support provenance](support-provenance.json)
