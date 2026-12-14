# Erasure verification

The probe queries the two storage bounds, Church tuple scope, original shift service, product clause, all-source induction, model allocation, width bound and closed EA sentence. [Marked declarations](Probe.v)

The standalone input archive contains all transitive project sources, the marked probe, the source hashes and dependency graph, the Dune declaration and the replay scripts. Extract it into an empty directory, activate the repository's pinned Rocq toolchain and execute `python3 worker.py`. To reuse exact source-matching dependencies, first run `python3 registered.py REPO ABSOLUTE_DUNE_BUILD/default`, then `python3 worker.py --registered`. Both modes compile the erasure library and the probe from frozen source, compile the pristine baseline independently and recursively kernel-check both roots. [Frozen replay](inputs.tar.gz)

On macOS, the replay freshly compiled all ten erasure modules and the probe. It reused 1,752 project objects with matching source and object hashes. All nine marked assumption reports closed. The recursive kernel replay checked 1,962 libraries for the candidate and 150 for the independently rebuilt pristine baseline. Both context summaries contain only upstream dependent functional extensionality. [Receipt](receipt.json) · [Commands, logs and object hashes](evidence.tar.gz) · [Archive hashes](SHA256SUMS)
