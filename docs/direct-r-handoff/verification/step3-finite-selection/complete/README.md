# Complete HFinite realization on the stopped branch

The independent run compiled the 26 frozen units and two probe files. All 52 production and 11 probe assumption reports closed. At 01:30:34 UTC on 3 December 2026, Rocq completed recursive checks on all 446 loaded libraries. The 418 inherited objects matched the preceding supplement exactly. The other 28 objects are exactly the frozen units and the two probes. The full assumption inventory matched the 150-library pristine baseline. A separate readback verified all 446 objects and every member of both archives. Receipt SHA-256 is `6157ac92ef315e2969ae62659e60e4f7a3024b31a751cef6777b8a1bf3b61aad`. [Receipt](receipt.json) · [Sources](sources.tar.gz) · [Evidence](evidence.tar.gz)

`Complete.axioms` supplies every accepted HFinite axiom on an arbitrary selected report. The live-variable probe fixes the tuple before the physical axiom index, receiving world and assignment. It obtains validity from a genuine `CodedFragments.axiom_at i = Some p`. The closed prefix probe places the 18-field selection outside the entire conjunction over entries 0 through k, including the equality used for empty entries. `Complete.from_lines` accepts the original checker equation for an arbitrary certificate. `Complete.exercised k` realizes the stop and that prefix on sufficiently late split structures with explicit metatheoretic double-negation elimination. [Shared selection and open assignments](Shared.v)

The five-line HFinite certificate uses equality reflexivity, `Gen 0`, instantiation, `MP 2 1` and `Gen 3`. Its conclusion retains a free variable. Hw accepts the out-of-language term `Fn0 0` when the instantiated variable is absent. The checker rejects that term at a live occurrence, reversed MP indices, and a self-referencing Gen index. The encoded proof passes the original numerical checker. A separate live instantiation under a binder shifts an open double hierarchy application from index 3 to 4. The same chosen tuple realizes actual extensionality, hierarchy and separation tags at compound open terms and every standard numeral tag. [Literal checker cases](Checker.v)

The initial numeral probe attempted an unnecessary rewrite and failed. The accepted version applies the original Hw declaration `numeral_axiom_accepted`. All 26 frozen production source hashes matched in both runs. [Initial diagnostic](initial-probe.log)

Run the following from the repository root with the pinned predecessor objects present and fresh destinations.

```sh
d=docs/direct-r-handoff/verification/step3-finite-selection
python3 -B "$d/supplement/delta.py" "$d/selected-separation" \
  3b6f4e7b3546c4ebb98a816f80af4f72c87693bfae2a3d4948748ef8df34c657 \
  "$d/complete/freeze.json" FRESH_WORK FRESH_RECEIPT \
  "$d/complete/Shared.v" "$d/complete/Checker.v"
```
