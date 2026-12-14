# Rust Hilbert checker verification

On 29 November 2026 the following command exited 0. The driver builds the Rust library with warnings as errors, runs its literate example and seven regression tests, then compares its results with the compiled Rocq catalogue. It uses a fresh absolute build directory on each run. [Driver](check.sh) · [Test and comparison source](verify.rs) · [Run log](check.log)

```sh
env TMPDIR=/tmp bash docs/direct-r-handoff/verification/hilbert-rust-2026-11-29/check.sh
```

The tests exercise both S result indices, rejection of a discarded ill-typed K argument, beta comparison under binders, eta separation, malformed streams, multi-byte rank carry and checked postfix serialization. The comparison decodes each of the 66 labels at six rank assignments, checks its byte round trip and emits its actual normal subject and inferred type as original annotated PTS syntax. Rocq 9.2.0 computed both sides of all 396 pairs against `CatalogueHilbert.subject` and `CatalogueHilbert.declared_type`. These are ground comparisons of the executable.

Rust and rustdoc were 1.67.1. The Rocq build on OCaml 4.14.2 ran from 02:28:33 to 02:28:54 UTC and exited 0. Its catalogue dependency build printed 64 closed reports. The generated `HilbertExamples.v` under `/private/tmp/hilbert-rust.mcTkc7` has SHA-256 `26eeef3d54444b0ecb88a6a54d9a9d3e7deaa967963365c96aca1ac1c0b3cbb6`. The checked Rust source and axiom table hashes begin `c05c7920c33a` and `c9dc6cf752fe`. [Compiler output](check.log)

Two earlier probes exited 1. The default incremental Dune directory failed to find `MM0ArithmeticTyping.v` during dependency discovery in `_build/rocq-dev-logs/run.ygYmZo`. The fresh directory compiled the catalogue. The first `rocq compile` of the emitted examples could not resolve `ProductCatalogue.P1`. The emitter now imports the four individual catalogues explicitly.
