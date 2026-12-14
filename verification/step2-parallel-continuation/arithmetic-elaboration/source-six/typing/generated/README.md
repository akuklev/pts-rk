# Comparison at a common parent digit

`ApplicationStep.from_history` handles two literal tag-6 nodes in the same raw context with equal raw application subjects. It reads the operator and operand from both physical height trees. Both reads use one bounded comparison history at the sum of the parent heights and one common digit. It applies opening and erased instantiation to the original clause guards, then stores equal full tags and the signed classifier family all the way up to the supplied parent digit. The caller supplies the two actual raw clauses, the four child typing and tag rows, and the receiver inequalities `it 768 Q ≤ W,S`. The projection and instantiation jointly use 11,696 of the 16,384 positions.

`ConversionStep.from_history` handles tag 7 on either side, including when the retained peer is itself a conversion. Slot zero supplies the compared typing. Slot one is the original equality in the same checker. The left orientation reverses that edge before composition. Neither orientation requires a precomputed signed equality, a bound on the physical proof number, or a separately supplied bound on the height of the equality child.

`CommonSlot.open_slot` selects the digit at `base + 16384·r` and pays 16,384 positions up to the parent at `base + 16384·(r+1)`. `PhysicalRead.at_slot` opens one or both strict physical height credits and specializes the history at the two selected heights. `EqualityCredit.from_child` uses the fact that the equality child's successor height is bounded by the parent sum. Its source digit therefore precedes the common digit. It changes the equality interpreter's horizon field locally and keeps the checker, height graph, tower, and every erasure-site field. `SetupQuery.prepare` binds the original occurrence tagger separately from the shared zero-rank translation service.

The [receipt](receipt.json) covers seven fresh compiles and 13 independent closed signature probes. Of 2,795 loaded objects, the candidate kernel directly checked 124 and 2,671 matched prior accepted object digests. The candidate and fresh 150-library pristine kernel contexts matched. The [archive](evidence.tar.gz) contains the exact statements, source snapshot, commands, stage exits, complete logs and object coverage. The [normal Dune targets](normal.json) passed with one job.

With the normal targets built, replay from the repository root using

```sh
python3 verification/step2-parallel-continuation/arithmetic-elaboration/source-six/typing/verify.py _build/rocq-dev-step2-receiving _build/manuscript-arithmetic-elaboration verification/step2-parallel-continuation/arithmetic-elaboration/source-six/typing/generated/roots.json
```
