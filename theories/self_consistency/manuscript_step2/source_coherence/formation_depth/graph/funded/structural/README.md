# Funded structural replay

Each entry supplies `ManuscriptFundedReplay.Rules.at_rule` for the indicated original instruction in both cut and weakening mode.

| Original rank | Declaration | Physical replay |
| --- | --- | --- |
| 0 | `Empty.rule` | An empty source context forces the active tape to its seed. |
| 1 | `Extend.rule` | Use the seed at the base. At a later digit, recover the last binder edge and send the original declaration child down its predecessor tape. |
| 2 | `Sort.rule` | Preserve the named sort and zero classifier and issue the original context child. |
| 8 | `Logical.refl` | Issue the original typing child. |
| 9 | `Logical.sym` | Issue the original signed child with the endpoints exchanged. |
| 10 | `Logical.trans` | Select one image of the original midpoint and use it in both signed child requests. |

`Flat.run` selects funded images and their receiver scopes for the five instructions 7, 8, 9, 10 and 15. It consumes a `Flat.visit` for the selected instruction. The conversion visits for 7 and 15 belong to the separate change library. [Shared interface](Flat.v)

`Previous.shorten` takes the literal predecessor digit and last edge, divides the tape at the original digit width, and proves the shortened tape satisfies the predecessor path formula. `ExtendStep.replay` inverts the receiver's extended context to obtain its predecessor context and declaration scope. The original source child supplies the measured height edge. [Prefix](Prefix.v) · [Predecessor](Previous.v) · [Extend replay](ExtendStep.v)

The private direct check uses Rocq 9.2 with OCaml 4.14.2 and the frozen funded-source dependency set. The receipt contains source and object hashes and the exact direct compiler arguments. Candidate and pristine acceptance are separate. [Verification receipt](verification/receipt.json)
