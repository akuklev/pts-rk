# Replaying Returning and NormalEntry.Entry

The package contains all 250 scratch Rocq sources imported by these two checked objects. Every source appears once under its original logical library name. The matching repository supplies 2,556 libraries and the switch supplies 235. The optional official-sources.tar.gz supplies the complete source inputs named by the five original Dune theory declarations. These two archives and a pinned switch suffice on another computer.

| Original root | Scratch sources | All libraries | Import edges | Closed reports at root |
| --- | ---: | ---: | ---: | ---: |
| AnchoredCut.Returning | 230 | 3,021 | 67,546 | 4 |
| NormalEntry.Entry | 156 | 2,858 | 64,543 | 3 |
| Union | 250 | 3,041 | 67,680 | 7 |

Returning.from_original_tree supplies the physical original returning-beta cut. Entry.from_source builds a coded depth with its original Natural evidence and two original proof trees in one bounded checker. It takes Readback.comparison explicitly. The comparison for a dependent application that changes the classifier remains open. See src/AnchoredCut/Returning.v line 20, src/NormalEntry/Entry.v line 77 and src/NormalEntry/Readback.v line 42.

## Toolchain

Use Python 3.9 or later on a 64-bit system with opam. To provision an opam switch with the matching packages, run the following commands in a shell with access to the corresponding opam package repositories.

```sh
opam switch create returning-entry ocaml-base-compiler.4.14.2
eval "$(opam env --switch=returning-entry --set-switch)"
opam install dune.3.23.1 rocq-prover.meta.1 rocq-core.9.2.0 rocq-stdlib.9.1.0 rocq-equations.1.3.2+9.2
```

## Replay on a second computer

Place returning-entry.tar.gz, official-sources.tar.gz and SHA256SUMS in an empty directory. Run these commands there. On macOS, `shasum -a 256 -c SHA256SUMS` also verifies the downloads.

```sh
sha256sum -c SHA256SUMS
tar -xzf returning-entry.tar.gz
tar -xzf official-sources.tar.gz
python3 returning-entry/replay.py --repo "$PWD/official-sources" --work "$PWD/run" --jobs 2 --recursive
```

A matching full checkout can replace official-sources. The snapshot contains the exact seven build files and all 6,223 .v files explicitly listed in their five theory declarations. Dune needs that larger set to interpret the original declarations. The proof dependency manifest identifies the 2,556 modules reached by the two roots. A checkout revision alone cannot identify the complete checked source state.

The driver verifies package versions and source hashes, builds the six official Dune targets in a new build directory and compiles the scratch libraries in dependency order. The recursive checker then visits both roots, verifies the checked library set and compares the context summary with pristine. The final step reads the new Rocq object summaries and verifies each required digest, each root's closure and the complete named import graph. Look for exit 0 and run/verified.json. Each command has its own UTC timestamps, exit and log hash under run/logs.

To reuse matching official Dune outputs, add `--dune-output /absolute/path/to/build/default`. The driver constructs a load path restricted to the manifest's official objects and freshly compiled scratch sources. Official outputs must include ArithmeticRelativeHornClosure. The repository source manifest and build files are verified in this mode too. To independently recheck a completed run, add `--check-built /absolute/path/to/old/run`, supply its official Dune output and choose a new empty --work directory.

The default checker mode traverses the bodies of all scratch modules and opens the two standard implementations used in the assumption comparison. The --recursive option checks the entire library closure. The pristine footer comes from PTSrk.Ranks at revision 723cf2ec61c737ae82ba33d2e7db44f650122b0e. Its SHA-256 is 59fe9e287a60ff4a7ba46d7baeea10ed964344aa7a3739de7fb85ff8cabaf1f4.

## Manifest and source provenance

manifest.json gives source SHA-256 values, scratch imports, Dune targets, original root object hashes, per-root closure hashes and the combined import-edge hash. repository.sha256 is the line-oriented repository hash list. root-membership.json lists libraries exclusive to each root. All other names in the manifest belong to both. entry-origin.json identifies the checked Entry build, object, source, verifier, receipt and upstream checker log by hash.

On the source machine all 20 additional NormalEntry sources matched the live .v files, the checked sources, the per-stage hashes and the archived .v files. All 2,838 common module identities and their required digests agree between the two original object graphs. The standalone Returning inventory separately checks all twelve overlapping pristine source files and resolves the two stale source sidecars by byte-for-byte object reproduction.
