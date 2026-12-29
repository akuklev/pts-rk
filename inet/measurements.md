# Adaptive interaction-net checker

Run the following commands at the repository root. The release executable
embeds the rules packed by [Cargo](../runtime/build.rs). The checker
loads and validates one replacement graph at a time. See the [loader
example](../explicit/intnet-checker-exposition.pdf#page=9) for the port encoding.

```sh
cargo build --release --locked --manifest-path runtime/Cargo.toml
python3 inet/benchmark.py runtime/target/release/pts-rk-runtime --memory
```

[benchmark.py](benchmark.py) invokes `check-combined` in a fresh process for
each trial. The timer includes startup, input on stdin, XPR7 conversion, table
loading, graph construction, reduction and exit. It excludes compilation.
The Rust program also prints a separate internal timer for graph construction
and reduction. Each process runs the interaction net on one thread. A round
counts all the pairs enabled at its start, even when the runtime can proceed
directly from one pair to its unique successor.

## Results

The [consistency proof](../explicit/examples/consistency.xpr) contains one
closed declaration. The benchmark constructs the library from two identity
functions and 24 proofs that each make two calls to earlier statements.
The full-width control appends a declaration at universe rank 2,048 to the
library. Each file was accepted. Changing the final type of the shared file
led to rejection.

| Input | Serial bits | Internal bits per word | Rounds | Interactions |
| --- | ---: | ---: | ---: | ---: |
| Consistency | 731,880 | 15 | 10,944,160 | 16,761,519 |
| Shared calls | 16,000 | 11 | 1,177,131 | 8,152,036 |
| Full-width control | 16,240 | 20 | 1,394,984 | 8,455,910 |

## Apple M1 Pro, macOS

Five runs of the Rust 1.94.0 release build gave these wall times in seconds.
The malformed and full-width controls run outside the timed series.

| Input | Run 1 | Run 2 | Run 3 | Run 4 | Run 5 | Median |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Consistency | 0.207329 | 0.218437 | 0.215003 | 0.211159 | 0.242539 | 0.215003 |
| Shared calls | 0.176663 | 0.160880 | 0.139117 | 0.138136 | 0.159299 | 0.159299 |

The `--memory` option starts five additional processes per input. On macOS,
`wait4` supplies the peak resident set of each child in bytes. Each peak
includes the table, the input, the graph and the rest of the process.
The benchmark also supports Linux, where it converts KiB to bytes.

| Input | Run 1 | Run 2 | Run 3 | Run 4 | Run 5 | Median MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Consistency | 16,695,296 | 17,072,128 | 16,678,912 | 16,924,672 | 16,941,056 | 16.14 |
| Shared calls | 13,402,112 | 13,336,576 | 13,418,496 | 13,451,264 | 13,303,808 | 12.78 |
| Full-width control | 13,451,264 | 13,418,496 | 13,516,800 | 13,402,112 | 13,467,648 | 12.83 |

The benchmark checks the serial stream digest of the consistency proof and
the exact verdict, rounds and work of each successful run. Use `--paired`
to include `check-small` in alternating order. The following SHA-256 digests
identify the timed XPR7 inputs before conversion.

- Consistency `46fe3b3624a3a20b931ba7e49b6887698bd5643368f5919dbaac99e5cdcf0a96`
- Shared calls `eca435b312abab68ca9643f8df575aede16066343f580022470d8d028175dd61`
