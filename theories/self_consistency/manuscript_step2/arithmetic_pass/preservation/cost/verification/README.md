# Certificate pricing verification

All fourteen modules in `ManuscriptPassCertificateCost` and the probe were freshly compiled on macOS with pinned Rocq 9.2 and OCaml 4.14.2. All fifteen marked assumption reports closed. The compilation receipt records the actual arguments, exits and source, object and log hashes. [Probe](Probe.v) · [Fresh compilation](compile.json)

The archive contains the frozen transitive project sources, their manifest and the exact worker and object-selection scripts. For a source-only replay, extract into a fresh directory, activate the pinned toolchain and run `python3 worker.py`. For a source-matched registered replay, first run `python3 registered.py /absolute/repo /absolute/dune-build/default`, then `python3 worker.py --registered`. Both paths recursively check the candidate and independently rebuild the pristine baseline. [Frozen inputs](inputs.tar.gz)

The macOS replay freshly compiled 14 library modules and its probe. All 15 marked assumption reports closed. The recursive kernel check covered 2,010 candidate libraries and 150 pristine libraries. The two context summaries agree on the single upstream dependent functional extensionality axiom. The worker reused 1,796 project objects with matching source and object hashes. [Receipt](receipt.json) · [Exact commands, logs and object hashes](evidence.tar.gz) · [SHA-256](SHA256SUMS)
