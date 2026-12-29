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
| Consistency | 731,880 | 15 | 14,989,754 | 16,798,032 |
| Shared calls | 16,000 | 11 | 1,515,554 | 12,424,084 |
| Full-width control | 16,240 | 20 | 1,801,676 | 12,510,146 |

## Apple M1 Pro, macOS

Five runs of the Rust 1.94.0 release build gave these wall times in seconds.
The malformed and full-width controls run outside the timed series.

| Input | Run 1 | Run 2 | Run 3 | Run 4 | Run 5 | Median |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Consistency | 0.354742 | 0.322185 | 0.316805 | 0.326467 | 0.366009 | 0.326467 |
| Shared calls | 0.216951 | 0.212699 | 0.193170 | 0.201870 | 0.204112 | 0.204112 |

The benchmark checks the serial stream digest of the consistency proof and
the exact verdict, rounds and work of each successful run. Use `--paired`
to include `check-small` in alternating order. The following SHA-256 digests
identify the timed XPR7 inputs before conversion.

- Consistency `46fe3b3624a3a20b931ba7e49b6887698bd5643368f5919dbaac99e5cdcf0a96`
- Shared calls `eca435b312abab68ca9643f8df575aede16066343f580022470d8d028175dd61`
