# Effective fragments of the finite-numeral extension of H

`axiom_at : nat -> option formula` enumerates precisely the formulas accepted by Hw's original THFinite axiom function. It decodes positive binary trees and checks the canonical tag number. If the tag is a numeral axiom its ordinal index is smaller than that number, by Hw's bound on every encoded atom. Consequently the completely specified finite model `model k` of the preceding finite-model construction satisfies every axiom emitted through index `k`, under every variable valuation. Its finite carrier comes with a duplicate-free exhaustive list. The enumerator and model depend computably on their inputs. [Enumerator and prefix theorem](CodedFragments.v)

A different bound applies to actual proof packets. For a checked THFinite proof, take the largest numeral index on its axiom lines, or zero if there is none. `packet_model` shows that its conclusion holds in precisely the model built at this height. Its argument uses the same chronological lines, including unused axioms, through Hw's original Hilbert checker. This supplies the external finite-model input to the Appendix A construction. Defining the two branches of Visser’s interpretation *inside* Robinson arithmetic remains open. [Original finite models](../finite-models/CHECKS.md)

A single standard level cannot exhaust the finite-numeral extension. In this very model `numeral_exact` proves that the original H sentence asserting the existence of numeral `n` holds exactly when `n ≤ k`. In particular the next numeral axiom fails. The proof extracts the predecessor in the original object formula and bounds its Ackermann bit from below. This identifies a specific obstruction to selecting one fixed level for Visser's entire interpretation. [Numeral boundary](LevelBoundary.v)

Rocq 9.2 freshly compiled the source against six Hw files matched to the multipart bundle index and the two finite-model files. All three named declarations gave closed assumption reports. The recursive kernel checked 171 libraries. Its complete context matched the unmodified Hw check across 168 libraries. [Receipt](result.json) · [Commands, logs and version](acceptance.tar.gz)

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/finite-presentation/replay.py _build/hw-nov30/fresh-finite-presentation
```

The current replay also checks the exact numeral boundary, for four closed reports and 172 recursively checked libraries. [Current receipt](boundary.json) · [Commands and logs](boundary-logs.tar.gz)
