# Unrestricted hierarchy, guarded W2 and two-coordinate replay

Two independent kernel runs cover the optional Hw client and the original PTS classifier. Each uses Rocq 9.2, reports its recursive closure and compares its kernel assumption inventory to pristine upstream. The arithmetic proof takes classical double-negation elimination as an explicit theorem argument. [Receipt](receipt.json) · [Source snapshot](sources.tar.gz) · [Run transcripts](evidence.tar.gz)

| Test | What the independent probe checks |
|---|---|
| Full hierarchy | Two distinct de Bruijn variables, the actual three Hw lines, both checkers, the finite selector and both formulas of the combined translation. Under DNE the closed translation has no deduction in R. The stopped formula alone defeats every successor-branch replacement. [Arithmetic probe](Literal.v) |
| Positive R witnesses | For each standard outer code and an arbitrary admitted second argument, the forward implication returns an actual witness. The full-coordinate case also works with a nonstandard outer representative. [Standard sets](../../../../theories/self_consistency/hw_transfer/RankWitness/StandardA.v) · [Full-coordinate sets](../../../../theories/self_consistency/hw_transfer/RankWitness/Stopped.v) |
| Proof replay | A shared formula DAG expands at a pinned target to two axioms, modus ponens, and two generalizations. An older free variable survives the inner binder, and the same capacity interprets all five lines. [Expanded specimen](../../../../theories/self_consistency/hw_transfer/RepresentativeReplay/Specimen.v) |
| Guarded W2 | The literal PTS probe spells out the multiset binder, its admission guard, both implications and both observational equalities. It checks the closed witness with the original typing relation. The endpoint separately proves proper descent and distinguishes the two hull members. [Independent PTS probe](../../../../theories/self_consistency/hw_transfer/HullTest/Probe.v) · [Endpoint](../../../../theories/self_consistency/hw_transfer/HullTest/Endpoint.v) |

Run these from the project root with two fresh destinations. The arithmetic replay consumes the previously verified optional hierarchy build. The hull replay rebuilds its source and upstream inputs independently.

```sh
python3 theories/self_consistency/hw_transfer/RankCountermodel/replay.py _build/witness-next --hierarchy _build/step3-hierarchy-run/verified
python3 theories/self_consistency/hw_transfer/HullTest/replay.py _build/hull-next
```

The first arithmetic integration attempt dropped an earlier directory mapped to the same Hw namespace. The final replay preserves the ordered load path and compiles the original sources. The archived records distinguish development diagnostics from the final checks. [Predecessor receipt](../step3-hierarchy-test/receipt.json) · [Revised roadmap](../../GOAL5-ROADMAP.md#remaining-work)

The arithmetic audit directly checked 411 libraries and obtained 62 closed assumption reports in 25 compiled units. The PTS run directly checked 219 libraries and obtained nine closed assumption reports, including an independent typecheck of the witness at the expanded classifier. Both inventory footers agree byte for byte with pristine upstream. The dedicated PTS receipt provides its full recursive source replay and archive. [PTS receipt and archive manifest](../../../../theories/self_consistency/hw_transfer/HullTest/verification/receipt.json)
