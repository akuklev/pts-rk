# Explicit PTS-rk in Rocq

The development uses the original scoped syntax, β-reduction, rank rules and typing judgment. The [main manuscript](../../explicit/Explicit_PTSrk.tex) presents the direct word RAM and the interaction net on serial bits. It also derives the same serial-input time and work bounds for a CREW PRAM by implementing the radix passes with prefix sums. The [extended version](../../explicit/Explicit-PTS-rk-extended.tex) contains all eleven labeled results below, including the separately mechanized PRAM checker. Both PDFs link to the same [offline Rocq sources](../../explicit/rocq.html).

[RadixPhysicalVerification.serial_verification](research/RadixPhysicalVerification.v) verifies both formats from the raw serial bit stream to a single Boolean output. It characterizes acceptance by the encoded tree judgment or checked theorem file. For a fixed word-width multiplier and an input of $n$ bits, the interaction net takes $O(n+1)$ rounds. Tree certificates use $O(n+1)$ interactions. Compact certificates use $O((n+1)\log(n+2))$ interactions irrespective of statement length. These bounds cover empty and malformed inputs. The same module checks the two finite rule signatures.

[RadixRAMTreeVerdict.raw](research/RadixRAMTreeVerdict.v) gives the tree trace. On compact files [RadixCompactEvents.serial](research/RadixCompactEvents.v) keeps the original word bank while constructing the directories and the typing queue. [RadixCompactIssued.execute](research/RadixCompactIssued.v) accounts for every ordinary or shared request. [RadixCompactRetire.prepared_retire](research/RadixCompactRetire.v) disposes of the private tables before the saved program resumes. [RadixCompactSerialVerdict.raw](research/RadixCompactSerialVerdict.v) joins these stages in one trace on the same input. [RadixSharp.accepted_family_work](research/RadixSharp.v) gives an accepted compact family on which the fixed naming sorts cost $\Omega(n\log n)$. The [extended checker](PRAMPortInteraction.v) uses its earlier statement-pair construction. [Proof and verification record](../../docs/direct-r-handoff/verification/explicit-adaptive-net/radix-work.md)

| Manuscript label | Kernel-checked result | Status |
|---|---|---|
| `paths` | Each nonempty path records its start and an offset and target for every contraction. A valid pair exists exactly for β-convertible terms. [Paths](Paths.v) | Complete |
| `rules` | All six explicit constructors, their erasures, explicit contexts, weakened lookup and literal checking. [Judgment](Judgment.v) | Complete |
| `erasure` | Both directions for well-formed ordinary contexts and syntactic uniqueness for a fixed explicit term. [Judgment](Judgment.v) | Complete |
| `budget` | All literal demands in the context and proof, including both cast starts and the claimed result, total at most twice the tree size. [Demands](Demands.v) | Complete |
| `linear` | The delayed type checker agrees with the judgment. The prefix validator recognizes exactly the ordered field trees with correct ends. The erasure index recovers every explicit subtree. Marked steps use a streaming substitution comparison bounded by the supplied target length plus one. [Views](Views.v) · [Framing](Framing.v) · [ErasureIndex](ErasureIndex.v) · [MarkedCheck](MarkedCheck.v) · [Streaming](Streaming.v). The raw decision, linear time and linear space are proved for every record array. [RAMLinear](RAMLinear.v) | Complete |
| `file` | A scoped ordered certificate with rigid earlier names, compact applications under binders, checked entries, elimination into original closed typing and the one-entry converse. [TheoremFile](TheoremFile.v) | Complete |
| `mn` | Raw framing, scope, decision, time bounded by input length plus the cited statement lengths, and linear space. A local scope stack and an absolute global table share earlier statements. The proof counts fixed-size word and pointer operations. [WordBounds](WordBounds.v) · [CompactMachine](CompactMachine.v) · [CompactRefinement](CompactRefinement.v) | Complete |
| `pram` | The deterministic CREW checker starts at the raw word bank, builds all auxiliary tables and accepts precisely the represented tree judgments or checked compact files. For $r$ input records, lane-instruction span is $O(\log^3(r+2))$. Work is $O((r+1)\log^4(r+2))$ for trees, with an additional factor of $1+\lfloor\sqrt{r}\rfloor$ for compact files. [PRAMTheorem](PRAMTheorem.v) | Complete |
| `first` | The first hole gives the exact prefix offset of the unique closed argument. The raw-tree substitution agrees with original PTS substitution, including under binders. [ClosedTarget](ClosedTarget.v) · [Projection](Projection.v) | Complete |
| `pair` | With the preprocessed interval and closedness tables, the three-way decision is exact, with linear total vertex visits and logarithmic levels. A size check and four block-name reads test an actual argument. [PairTest](PairTest.v) · [PairSchedule](PairSchedule.v) · [GlobalNames](GlobalNames.v) | Complete in the preprocessed-table model |
| `inet` | A fixed finite Lafont signature checks both formats and returns the verdict on the designated wire. The bounds cover balanced words, serial words, and arbitrary serial bits, including malformed lengths. Every sound head-only reader takes linear rounds on every accepted stream. [PRAMPortInteraction](PRAMPortInteraction.v) · [PRAMInteraction](PRAMInteraction.v) | Complete |

A variable at a global position represents a rigid name in the outer part of a telescope. Local binders extend the inner part. The file expansion uses the embedding of the earlier names under every intervening binder. It applies the original substitution lemma when instantiating the globals with their previously checked proofs.

The [verification receipt](../../docs/direct-r-handoff/verification/explicit-pts-complete/receipt.json) records the final kernel check, assumption comparison, source coverage and PDF links.

## Reproduce the checks

From the repository root, run

```sh
bash tools/check-rocq-dev.sh @theories/ExplicitPTS/audit
bash explicit/tools/check-rocq.sh
make -C explicit verify
```

The first command gives incremental compiler feedback. The second runs a fresh build and recursive kernel check with Rocq 9.2, rebuilds pristine upstream at `723cf2ec61c737ae82ba33d2e7db44f650122b0e`, compares the aggregate assumption reports, and checks coverage of the sources and named declarations. It prints the directory containing the commands, timestamps, logs, exit codes and source hashes. The third rebuilds the main paper, checks the examples, and validates the Rocq links in both PDFs.

The [Rocq codec](RecordCodec.v) counts four words per prefix record, with one unsigned numeric payload and end offsets measured in records. The PRAM assumes logarithmic input word width and counts lane operations. The net represents bits explicitly and charges each active-pair contraction. Its balanced-word interface specifies the tree shape, occupied prefix, blank padding, and word-width bound. The raw serial-bit interface accepts every bitstring as input. The Kotlin and Wasm programs use the [XPR6 byte format](../../explicit/FORMAT.md). The proofs cover the Rocq record model. The executable implementations and their XPR6 readers are tested separately.
