# Representative binder replay

From the repository root, choose a fresh output directory and run

```sh
python3 theories/self_consistency/hw_transfer/RepresentativeReplay/replay.py _build/representative-replay-next
```

The script uses the compiler and ordered load paths from the successful `HierarchyTest.Replay` stage in `_build/step3-hierarchy-run/verified`. Pass `--hierarchy PATH` to use the completed output of another hierarchy replay at its recorded paths. [Hierarchy replay](../HierarchyTest/replay.py)

For a combined audit, compile these units in order under their named namespaces.

1. `ProofLines.FormulaTable`, `ProofLines.AxiomLookup`, `ProofLines.Replay`, `ProofLines.PinnedReplay`
2. `RepresentativeReplay.Frame`, `RepresentativeReplay.Trace`, `RepresentativeReplay.Specimen`

`Specimen.packet_checked` checks the five-line Hw packet. `Specimen.at_capacity` derives its two-coordinate translation in R for an arbitrary capacity term. The standalone command compiles all seven units and records per-unit exits, source and object hashes, compiler output and closed assumption reports in the output directory. [Specimen](Specimen.v)
