# Adaptive interaction-net checker

Run the following commands at the repository root. The release executable
embeds the rules packed by [Cargo](../runtime/build.rs). The checker
loads and validates one replacement graph at a time. See the [loader
example](../explicit/intnet-checker-exposition.pdf#page=10) for the port encoding.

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
| Consistency | 731,880 | 15 | 9,221,397 | 16,612,739 |
| Shared calls | 16,000 | 11 | 1,161,190 | 8,260,759 |
| Full-width control | 16,240 | 20 | 1,368,240 | 8,557,482 |

## Apple M1 Pro, macOS

We ran the command above five times with Rust 1.94.0. Each invocation
starts five fresh processes for each timed input. The first five columns
give the median wall time in seconds within each batch. The last column
uses all 25 observations, including the slow first batch. The malformed
and full-width controls run outside the timed series.

| Input | Batch 1 | Batch 2 | Batch 3 | Batch 4 | Batch 5 | Overall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Consistency | 0.412244 | 0.193979 | 0.191864 | 0.206986 | 0.198336 | 0.203664 |
| Shared calls | 0.134864 | 0.105148 | 0.117814 | 0.125775 | 0.105761 | 0.117814 |

The `--memory` option starts another five processes per input in each batch.
The table reports median peak resident size in MiB. On macOS, `wait4`
reports bytes and on Linux the benchmark converts KiB to bytes.
The peak includes the table, input, graph and the rest of the process.

| Input | Batch 1 | Batch 2 | Batch 3 | Batch 4 | Batch 5 | Overall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Consistency | 16.12 | 16.12 | 16.16 | 16.48 | 16.14 | 16.16 |
| Shared calls | 12.70 | 12.69 | 12.69 | 12.70 | 12.64 | 12.69 |
| Full-width control | 12.73 | 12.78 | 12.75 | 12.73 | 12.70 | 12.73 |

The benchmark checks the serial stream digest of the consistency proof and
the exact verdict, rounds and work of each successful run. Use `--paired`
to include `check-small` in alternating order. The following SHA-256 digests
identify the timed XPR7 inputs before conversion.

- Consistency `46fe3b3624a3a20b931ba7e49b6887698bd5643368f5919dbaac99e5cdcf0a96`
- Shared calls `eca435b312abab68ca9643f8df575aede16066343f580022470d8d028175dd61`
