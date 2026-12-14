# Step 3 uniform interpretation test

The registered Step 2 proof and the external Hw checker compile together on one current `PTSrk.Syntax` ABI. Under the explicit parameter `forall P : Prop, ~~P -> P`, `UniformTarget.Actual.deduction` proves `Provable TH (full_nat_translation 0 encoded_C)`. `Actual.checked` gives the accepted Hilbert certificate and numerical checker output at that same formula. The tests leave the potentially enormous certificate symbolic. [Core receipt](receipt.json) · [Initial transfer and provenance](intake/README.md)

| Declaration | Checked conclusion and scope |
|---|---|
| `UniformInstance.Trial.finite_control` and `actual_control_fails` | For any two externally chosen finite levels and the stated classical parameter, the actual deduction yields an original PTS term at the selector classifier. That very term fails typing at `Admission.at_all body` for every body. |
| `Trial.no_conversion` | For **every** pair of structural schemes passed through this functional R translation, the full target classifier is definitionally inequivalent to `Admission.at_all body`. This includes arbitrary choices of the prospective Henkin scheme. |
| `Trial.requirements` | At the genuine accepted checker output, the two `Replay.needed` premises range over the axiom lines reached under the positive and negative selector guards. Supplying those deductions yields an inhabitant at the mixed classifier. General realization of the reached axioms remains open. |
| `UniformTarget.Successor.interpreted` | Object R derives `closed_branch -> a` for each of the nine quantified Q-minus clauses. The antecedent asserts successor closure of the actual good cut. |
| `UniformTest.Hierarchy.mixed_refutes` | A checked base-H hierarchy sentence has an R-refutable image under the tested ordinal classifier. The specimen uses the base `TH` checker. |
| `Uniform.Validation.level_size` | In standard arithmetic, every satisfying table has exactly the specified tower capacity. `StandardLevel.standard` separately proves the expected positive instances in object R. The original positive-capacity cycle and the zero-register fault have independent archived tests. |

The focused kernel covered 5,153 libraries. It checked 48 directly and verified 5,105 against earlier accepted object digests. All 119 named assumption reports closed. The kernel context matched the fresh 150-library pristine baseline byte for byte. The closure contains 239 Hw, FOL and Undecidability objects with checked external provenance. The source manifest covers 41 production units, including all six owner roots, and three independent probe modules. [Kernel logs, manifests and assumptions](evidence.tar.gz) · [Directly checked sources](sources.tar.gz) · [Historical positive-cycle test](capacity-regression/README.md) · [Final selector test](final-f17f5e06/receipt.json)

## Replay the core snapshot

The full source archive contains all 4,942 non-switch sources loaded by the kernel, including the Hw port, the original PTS developments and the registered Step 2 root. The remaining 211 objects come from the pinned switch. The source archive is 5,633,644 bytes. Its SHA-256 is `de17c92c5ca89d8def56ab47f254957141cfca3e04df071f081d9791f6a41e09`. The core receipt SHA-256 is `61cb00077a8e017222e936b0191484725e561a776a237f33f2abd104ffe57df3`. [Full sources](full-sources.tar.gz) · [Replay script](replay.py) · [Pinned toolchain](../../../DirectR-CI.md)

Run these commands from the repository root in the pinned Rocq 9.2 switch. Each invocation takes a **new** working directory for its outputs. The first command verifies and extracts every source, requiring only Python. The second additionally verifies all frozen project object digests, repeats the earned-delta kernel check, matches all loaded switch digests and reruns the 119 assumption reports.

```sh
e=docs/direct-r-handoff/verification/step3-uniform-test
w=$(cat _build/step3-uniform-audit-path)
r=$(mktemp -d)
python3 "$e/replay.py" "$r/src-check" --sources
python3 "$e/replay.py" "$r/kernel-check" --frozen "$w/joint/frozen"
```

With only the archives and the pinned switch available, the following command rebuilds the complete source closure in the dependency order computed by `rocq dep -sort`, then runs a recursive kernel check from the same roots. This full cold rebuild is an optional long run. Acceptance used the tested frozen-object replay above and an independently rebuilt pristine baseline.

```sh
python3 "$e/replay.py" "$r/cold" --rebuild
```

For a new independent client on this checkout, use the compiled map that contains the actual Hw transfer, the repaired selector and all the core endpoints. The client source and its build outputs belong in a private directory.

```sh
python3 "$w/repaired/rocq.py" compile -q -Q "$client_dir" Client "$client_dir/Probe.v"
```

## Final supplement

Eight frozen units add object-R capacity uniqueness at every external numeral height, positive R and PTS instances for the empty-set and separation sentences, and a single external Henkin model for all standard numerals and the actual Hw target. An independent R deduction rejects the historical `level 4 4` cycle on the repaired selector. The supplement covered 5,138 libraries and all 28 named reports closed. [Supplement receipt and theorem scopes](supplement/README.md)
