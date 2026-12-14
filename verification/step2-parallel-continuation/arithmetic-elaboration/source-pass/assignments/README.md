# Changed-context comparison

The source library is `ManuscriptSourceAssignments`. The adapter that consumes the same-context induction is `ManuscriptAssignmentHeight.Operand`. The declarations and their mathematical premises are documented next to the source. [Proofs and entry points](../../../../../theories/self_consistency/manuscript_step2/source_coherence/assignments/README.md)

The registered build directory is `_build/rocq-dev-step2-receiving`. All incremental builds used one compiler job after the shared-host load request. [Registered commands, stage times and digests](registered-builds.json) · [Build logs](registered-builds.tar.gz)

Rocq 9.2 checked the 19 assignment roots on macOS arm64. The recursive base covered 3,440 libraries, including all 3,203 project modules in 43 logical namespaces. The separate pristine kernel run checked 150 libraries. After generalizing the raw tag table in `ConversionAction.physical`, all 3,439 other object digests matched the recursive check. The amended object passed a direct kernel check. The fresh probe on the final objects printed all 27 marked declarations closed, and the kernel context matched pristine byte for byte. The aggregate context on each side lists Stdlib dependent functional extensionality. [Final receipt](receipt.json) · [Recursive reports and object inventories](evidence.tar.gz) · [Amended declaration and final object inventory](amendment.tar.gz)

## Portable source check

Extract `sources.tar.gz` into an empty directory with the pinned switch active and run the following there. The runner defaults to one Dune job, builds both source trees with the cache disabled, prints the marked assumptions, recursively checks all roots and compares the candidate and pristine kernel contexts.

```sh
python3 linux.py
```

The archive includes the final sources, the source hash inventory, the map back to the registered checkout, the original Dune registrations and the fresh-build driver. The registered object checker freezes the actual build dependency graph before inspecting any theorem. The amendment checker verifies the separate raw table for the conversion tag action against the recursive base. [Source-only replay](sources.tar.gz) · [Registered verifier](verify.py) · [Amendment verifier](finalize.py)
