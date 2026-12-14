# Recovering an original formation at a physical descendant

`Recovered.at_occurrence` starts with the measured trace entry, a physical occurrence in its input tree and the accepted judgement there. EA obtains the descendant's binary row with length bounded by the root length, then constructs the completed original formation packet. [Proof](../../../../../theories/self_consistency/manuscript_step2/source_coherence/height/formation_join/Recovered.v)

The pinned compiler closed all four marked reports. The independent kernel run uses the 4,543 project objects imported by this root, including the historical SourceInduction namespaces. Its exact invocation and process status are recorded in `_build/nov30-descendant-check`. The source-only assembly for the separate public theorem has its own [cold receipt](../source-typing-entry/README.md).

After the kernel run completes, its packager writes `receipt.json`, `sources.tar.gz` and `macos-evidence.tar.gz` here and reads the two archives back. To replay from those frozen sources, extract `sources.tar.gz` into an empty directory and run `opam exec -- python3 replay.py /absolute/path/to/extracted-snapshot --jobs 6` from this directory. The pinned switch is specified in [DirectR CI](../../../../DirectR-CI.md). The replay compares the four reports, project coverage and pristine context.
