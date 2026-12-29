# Adaptive interaction-net checker

Run the following commands at the repository root. The release executable
embeds the generated rule table.

```sh
cargo build --release --locked --manifest-path runtime/Cargo.toml
python3 inet/benchmark.py runtime/target/release/pts-rk-runtime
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
| Consistency | 731,880 | 15 | 10,917,729 | 16,734,023 |
| Shared calls | 16,000 | 11 | 1,268,257 | 10,444,721 |
| Full-width control | 16,240 | 20 | 1,479,271 | 10,687,100 |

## Apple M1 Pro, macOS

Five runs of the Rust 1.94.0 release build gave these wall times in seconds.
The malformed and full-width controls run outside the timed series.

| Input | Run 1 | Run 2 | Run 3 | Run 4 | Run 5 | Median |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Consistency | 0.247478 | 0.253992 | 0.245826 | 0.299532 | 0.261238 | 0.253992 |
| Shared calls | 0.199704 | 0.163773 | 0.167734 | 0.163799 | 0.158013 | 0.163799 |

The benchmark checks the serial stream digest of the consistency proof and
the exact verdict, rounds and work of each successful run. Use `--paired`
to include `check-small` in alternating order. The following SHA-256 digests
identify the timed XPR7 inputs before conversion.

- Consistency `46fe3b3624a3a20b931ba7e49b6887698bd5643368f5919dbaac99e5cdcf0a96`
- Shared calls `eca435b312abab68ca9643f8df575aede16066343f580022470d8d028175dd61`
