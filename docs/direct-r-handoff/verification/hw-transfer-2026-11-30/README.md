# PTSrk and the Hw transfer

The required Hw theorem is the forward, zero-margin DoubleS certificate theorem. For a closed predicate-arithmetic Π₁ formula φ accepted by Hw's recognizer and a checked EA35 proof at the exact target `DoubleS(φ)`, it yields an H18 proof at `full_nat_translation 0 φ`. The native statement has an explicit classical metatheoretic argument. The independent MM0 proof uses the fixed HOL28 metatheory. Its numerical checkers take the proof number first. [Fresh Linux verification, fixed specification, 61 negative controls and replay](linux-mm0/README.md)

The four parts in Downloads reassembled to 1,638,387,259 bytes, SHA-256 `3962fead6c47193d6292131027a06364cb5873e4b3d9f79d43a097cc19891ef0`. The workspace restore verified 19,489 files and created 37 managed links in scratch. The separately downloaded verification ZIP and the corresponding 251 files from the multipart archive match byte for byte. [Join](join.json) · [Workspace restore](restore.json) · [Verification profile comparison](linux-mm0/lineage.json)

The reusable proof sources are under the project theories directory. The links in each verification receipt resolve to those same source bytes. [Hw interoperability sources](../../../../theories/self_consistency/hw_transfer/README.md)

## Reuse and interfaces

| Starting point | Checked result or required interface |
|---|---|
| Original PTSrk functional EA deduction, including arbitrary bounded induction | The adapter preserves all natural deduction rules in the original Hw Hilbert calculus. Its empty-context conclusion supplies a checked chronological EA proof through Hw's constructive search. A bound on search or the number of unfolded lines would be additional evidence. [Deduction](../../../../theories/self_consistency/hw_transfer/HWDeduction.v) |
| An exact functional Hw formula | For every TEA-well-formed formula, including open ones, Hw derives both implications relating it to the encoding of its reading in PTSrk's EA. This allows local proofs at the decoded target. [Round trip](../../../../theories/self_consistency/hw_transfer/HWFunctionalTarget.v) |
| Project consistency over its doubled cut | A closed one-way inclusion from a second guard into the project guard, together with downward closure of that second guard, transports the literal consistency sentence to it. All bounded quantifiers in the matrix are included. [Internal EA deduction](../../../../theories/self_consistency/ArithmeticCheckerSubcut.v) |
| Pakhomov's particular Theorem 5.4 | Its conclusion concerns the Hw checker for the finite-numeral extension of H. An application to PTSrk Bottom would require an independent, cut-bounded transformation of both the proof and its trace. No such reduction was found. The exact source certificate for the generic zero-margin theorem now follows from either Step 2 deduction. |
| A concrete H proof at the target | H-to-HFinite preserves the original proof lines and re-encodes the theory tag. The external finite models, their canonical axiom enumeration and the proof-height bound are now checked. Visser’s two interpreted branches inside Robinson R and the downstream term construction remain open. [Effective finite models](finite-presentation/README.md) The bundle's Appendix A inventory lists this interpretation as open. [Certificate and interpretation boundaries](h-realization/HInterpretBoundary.md) |

The Linux kernel checked `step2_certificate classic d` and `step2_code_checked` for the actual PTS formula. Both comparison implications between the tower guards are genuine Hilbert EA deductions. Project height `h` matches Hw height `h+2` with the witness fields in reverse order. The result uses explicit metatheoretic double-negation elimination, supplied to Hw completeness. The missing project-specific mathematical input is precisely `d : derives [] ArithmeticCutCheckerTrace.consistency`. [Guard proof](cut-bridge/README.md) · [Exact checked source](cut-bridge/Step2Certificate.v) · [Linux kernel and pristine comparison](deductions/step2-certificate-linux.json)

The original archive's source and coverage inventory are under `_build/hw-nov30/work/roots/repository` and `_build/hw-nov30/work/roots/recovery/paper-coverage-20261130`. The selected historical native lineage uses Rocq 9.0.1. The new PTS bridge uses a hash-pinned subset of those sources rebuilt with the PTS Rocq 9.2 toolchain. The original archive remains in Downloads as four parts.

## Step 2 on both routes

The scheduled endpoint proof now handles a dependent product whose target fiber is the newly bound variable, including changes in both children. A separate arbitrary-declaration transformer constructs accepted original certificates for typing and signed equality beneath a common dependent suffix. The manuscript route needs to internalize this transformation once for all codes in object EA. The public route must derive the signed comparison of the actual lookup values at the next slot. The manuscript equality conversion (rule 15) already completes a signed packet uniformly in bounded EA, with 34 additional tower levels for the common table. The original public rule count remains 13/16. [Scheduled case](public-slot/README.md) · [Arbitrary-binder evidence](public-slot/binder-transport/README.md) · [Manuscript rule 15](source-packet/CHECKS.md)

## Which parts of Pakhomov enter this proof

The recovery inventory marks first-order membership induction (Lemma 5.1), the finite-margin equivalence (Lemma 5.2) and the zero-margin forward implication (Corollary 5.3) as covered by current MM0. It identifies the particular H consistency statement (Theorem 5.4) in the historical H18/native lineage. Corollary 5.3 is exactly the downstream implication needed here. The archive lists separate higher-order claims and the Appendix A interpretations as partial or open. Our later finite-model and enumeration proofs close the external finite-satisfiability obligation itemized there as U53/U55. [Paper, §5 and Appendix A](https://arxiv.org/pdf/1907.00877v2#page=23) · [Restored paper coverage inventory](../../../../_build/hw-nov30/work/roots/recovery/paper-coverage-20261130/paper-side/PAPER_COVERAGE_AUDIT_02.md) · [Finite fragments](finite-presentation/README.md)

For Step 2, the particular Hw proof gives a precise alternative test. In object EA one would have to compile every accepted annotated PTS Bottom tree and its trace to an accepted original THFinite contradiction packet within DoubleS. The raw checker rejection theorem can then be used directly. Neither its argument nor the known bound on the original PTS trace constructs this packet. Interpreting original typing literally as membership of Ackermann codes fails already on the project sort judgment `𝓤 0 : 𝓤 0`, because a member's code is strictly smaller. An alternative encoding would need to preserve annotated typing and prove its code bound for every accepted trace. Both source proofs in the roadmap can proceed without such a compiler. [Exact rejection theorem, trace bound and sort example](cut-bridge/README.md)

## Replay

Reassemble the parts with the supplied `join_hw_bundle.py`, unpack the seven bootstrap files, then run its `restore.py --profile workspace --restore` at a fresh destination. The exact commands are in the supplied `hw-bundle-download-tools/HANDOVER_TO_CODEX.md` and the package README. Use the repository's pinned toolchain environment, a built PTS theories directory, and a fresh output path for the optional cross-development checks.

```sh
python3 theories/self_consistency/hw_transfer/check.py \
  --hw-rocq _build/hw-nov30/work/roots/repository/rocq \
  --pts-theories _build/rocq-dev-step2-receiving/default/theories \
  --output _build/hw-nov30/replay-deductions
```

The program copies its pinned inputs to the fresh output directory, records every compiler and kernel exit, and preserves source hashes and logs. No upstream Hw checkout or historical object is modified.

The execution example uses a new predicate sentence with two unbounded variables and a third variable bounded by the second. Its final equality refers back to the outermost binder. The script generates separate EA and H proof lines from the computed targets, supplies the H candidate to the zero-margin translator, checks the returned H proof with the original checker, and challenges the same EA proof at the single-S source. Replay with the restored bytecode tools and an OCaml 4.14.2 runtime. [Example and rejection test](sample/check.py)

The literal PTS instance costs at least 20,486,253,364 bytes for a v1 EA packet and 60,975,790,014 for H. The shipped binary reader caps packets at 65,536 bytes. The bounds charge only two required occurrences of each target. A shared certificate with a verified expansion is therefore a separate implementation deliverable. The base predicate count is kernel-checked; the translated counts come from a recurrence compared with 21 codec controls. [Footprint, controls and replay](size/CHECKS.md)

The concrete closed source sentence has a shared representation with 32,052 rows, 780,598 bytes before compression and 200,825 bytes after compression. Its mathematical expansion is kernel-checked. The file was independently compared to the full extracted PTS formula, including a negative binder-capture control. [Shared file and exactness boundary](sharing/README.md)

The fresh native composition `NativeTransfer.PTSTransfer.transfer_step2` applies the bundled translator and both original H checks at this project's actual target. Any candidate list is permitted. After supplying `d`, the result guarantees a returned proof, zero margin, accepted lines and accepted numerical packet code. The full native Rocq 9.2 replay adapts proof scripts in 14 bundled Hw files and records their hashes; the declaration/definition outlines match the archive. The original Rocq 9.0.1 archive and independent MM0 check are separately identified. [Composition](native-transfer/PTSTransfer.v) · [Toolchain compatibility and checks](native-transfer/receipt.json)

The shared proof-line checker now has a constructive agreement theorem for the original line and numerical checkers at a caller-pinned target. It reproduced the 12-line example from a 266-byte proof and a separately supplied 821-byte target. It also reproduced all 226 lines of Hw’s successor example. The actual PTS proof still requires the Step 2 deduction and a practical candidate. [Shared-line checker and controls](proof-lines/README.md)

The full literal H target is also available as a 974,570-byte compressed structural table and the DoubleS target as a 961,453-byte table. A separate computation through the native interpretation checks the target relations and binder indices. [H and EA target files and checks](sharing/translated/README.md) · [Uniform EA price for the manuscript binder](public-slot/binder-transport/price/README.md)

At each externally fixed finite level, the diagram compiler gives an original functional-R deduction of the compiled sentence or of its negation according to satisfaction. It uses the real R4 disjunction for bounded universal introduction, and handles arbitrary Hw formulas. Uniform internal selection of the model and the Henkin branch remain open. [Fixed-level R compilation and verification](robinson-fragments/CHECKS.md)

The full H syntax table now loads as the shared proof checker’s pinned target. Positive and negative checks used the entire PTS instance as a parameter. The line list proves `P → P`, and the checker rejects it at `P`. The submitted proof for the actual `P` remains outstanding. [Full-target acceptance](proof-lines/actual-target/receipt.json)

The full project formula also reaches original PTS typing in each externally selected finite diagram. `step2_at_finite_level` returns an annotated closed term and its original typing proof given the literal Step 2 deduction and explicit classical metatheory. The type is the functional R translation of the finite-level diagram of the actual H target. Constructing the manuscript’s single interpretation `J` remains open. [Exact endpoint and fresh kernel check](fixed-level-pts/README.md)
