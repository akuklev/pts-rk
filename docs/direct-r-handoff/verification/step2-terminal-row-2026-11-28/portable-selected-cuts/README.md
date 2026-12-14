# Replay of the selected original cuts

This source bundle covers the conditional aggregate SelectedOriginal.Recovery and its entire Rocq import closure, including AnchoredCut.Returning, NormalEntry.Entry, Price and Opening, ActualRead.Atomic and Gate, all selected original cut modules and both application layouts. manifest.json lists the original root object hashes, per-root closure hashes, source hashes, Dune targets and a fingerprint of every named import edge. origins.json and main-receipt.json identify the original objects for the additional modules and the coordinator's fresh check. repository.sha256 lists every repository proof input.

Recovery.beta and Recovery.application require ActualRead.Gate.lambda_comparison. They yield original certificates at the first physical contracted digits. AppDigits.target instantiates the subject and classifier in None mode. In Some kind mode it supplies formation of the family at the recorded sort. Modes.v calls the public aggregate in both modes and checks the exact conclusions by definitional equality. AppInputs.funds and FromSource.beta bound the intermediate checker storage by tower level 531 in the two documented level-1100 windows. The lambda comparison and the terminal normalized higher endpoints remain separate obligations. These levels belong to the object-level EA bounds. Compiler time and memory are host measurements.

## Transfer and replay

Use this archive and SHA256SUMS with the existing official-sources.tar.gz from the Returning/Entry handoff. The official archive has SHA-256 8c5e7d8643303d9a53ed9128c390a99856cf0e8f12a823e1f20a266158cdf238. Put both archives and the new checksum file in the same directory. A matching full checkout can also supply the official sources.

Use 64-bit Python 3.9 or later, opam and the following switch pins. On a machine with the corresponding opam repositories configured, the switch can be provisioned as follows.

```sh
opam switch create selected-original ocaml-base-compiler.4.14.2
eval "$(opam env --switch=selected-original --set-switch)"
opam install dune.3.23.1 rocq-prover.meta.1 rocq-core.9.2.0 rocq-stdlib.9.1.0 rocq-equations.1.3.2+9.2
```

Run the following commands from the directory containing both archives. On macOS, use shasum -a 256 -c SHA256SUMS for the checksum command.

```sh
sha256sum -c SHA256SUMS
tar -xzf official-sources.tar.gz
tar -xzf selected-original-cuts.tar.gz
python3 selected-original-cuts/replay.py --repo "$PWD/official-sources" --work "$PWD/run" --jobs 2 --recursive
```

The cold path builds eight official targets with their dependencies in the new run directory. Add --dune-output /absolute/path/to/build/default to reuse official Dune results after checking their accompanying sources. The driver builds 281 scratch modules in import order. It kernel-checks both mode instantiations during compilation and uses rocq check on every library with --recursive. The final object reader verifies all 68,553 named edges, each emitted dependency digest, each root's closure, and the pristine assumption footer. Success produces exit 0 and run/verified.json. Individual command lines, UTC times, exits and stdout/stderr hashes are under run/logs.

The proof closure has 3,108 libraries, including 2,592 official repository modules and 235 switch libraries. A run on official cached objects measures the scratch compiles, kernel and checks. A full cold run also incurs the cost of rebuilding the official modules. Choose --jobs to suit available memory. For an independent recheck, use --check-built /absolute/path/to/previous/run and provide matching official Dune outputs and a new empty work directory.
