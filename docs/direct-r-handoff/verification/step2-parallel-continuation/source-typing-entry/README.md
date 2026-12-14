# Conditional deduction of the original cut consistency formula

The macOS replay rebuilt 3,044 frozen project modules from source. Rocq 9.2 recursively checked 3,245 libraries. Twelve marked assumption reports closed. The separate pristine run at `723cf2ec` checked 150 libraries and gave the same assumption context. [Machine receipt](macos.json)

`ManuscriptFormationJoin.TraceEndpoint.from_elaboration` concludes `ElementaryArithmetic.derives [] ArithmeticCutCheckerTrace.consistency`. Its three proof arguments supply source elaboration, paired typing preservation at positive count, and the typed operator, operand and result at a firing site. Step 2 still requires inhabitants of those three types. [Public declaration](../../../../../theories/self_consistency/manuscript_step2/source_coherence/height/formation_join/TraceEndpoint.v)

Extract [the frozen sources](sources.tar.gz) into an empty working directory and run `opam exec -- python3 -u linux.py` there with the pinned environment. The [evidence archive](macos-evidence.tar.gz) contains versions, commands, exit codes, kernel logs and marked reports.

| Archive | SHA-256 |
| --- | --- |
| sources.tar.gz | `95368b102c27d5ed1b521f0c0c336a98ed0ad0cc5473671fd294c1108e2c917b` |
| macos-evidence.tar.gz | `a559908a4fb25871ac8033c5dc6f2403fa4dc5946a47c8e8d4b92ac91d76824f` |
