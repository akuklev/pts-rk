# A signed conversion between two sort constants determines their ranks

`Endpoint.separate` takes an original checker model, its six-rule model and a signed conversion between two raw sort constants at an arbitrary depth. It derives equality of their index codes inside EA. `Endpoint.decoded` reads the numerical equality from two actual Natural rows. The proof stores the one-unit observation of the left sort, transports it across the signed conversion in a bounded table and opens the observation at the right sort. [Rocq statements](../../../../../theories/self_consistency/manuscript_step2/sort_separation/Endpoint.v)

The remote Linux replay rebuilt 745 project modules with the Dune cache disabled. Rocq 9.2.0 recursively checked 944 libraries and closed all eight named assumption reports. A fresh pristine build on the same host checked 150 libraries with an identical kernel context. The registered Dune endpoint also built on macOS. [Linux receipt](linux.json) · [Commands and diagnostics](linux-evidence.tar.gz) · [Source inventory and verifier](sources.tar.gz)

Extract the source archive into an unused directory and run `opam exec -- python3 -u linux.py` there. Freeze the current sources with `python3 docs/direct-r-handoff/verification/step2-parallel-continuation/terminal-separation/package.py --sort-separation /private/tmp/pts-sort-separation-current`.
