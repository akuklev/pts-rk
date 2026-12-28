# Paired measurements of the two serial file checkers

Run from the repository root. Both commands use the same release executable
and the same 32-bit port storage. The rules decide which path to take.
See [how the interaction net works](../explicit/intnet-checker-exposition.pdf).

```sh
cargo build --release --locked --manifest-path runtime/Cargo.toml
python3 inet/benchmark.py runtime/target/release/pts-rk-runtime
```

[The benchmark](benchmark.py) pipes each XPR7 file into a fresh process.
The clock starts just before process creation and stops on return, including
input, conversion, table loading, graph construction, reduction and exit.
The checker's own timer covers graph construction and reduction only.
Each process uses one thread for reduction. Both hosts used Rust 1.94.0.
The first, third and fifth pairs start with `check-small`. The others start
with `check-combined`.

## Deterministic results

Both machines accepted both files on every run with the following counts.
Both rejected the shared file after the benchmark changed the final rank.

| Input | Bits | Command | Rounds | Interactions |
| --- | ---: | --- | ---: | ---: |
| consistency | 731,880 | `check-small` | 69,386,717 | 334,574,427 |
| consistency | 731,880 | `check-combined` | 32,167,176 | 36,476,267 |
| shared | 16,000 | `check-small` | 3,296,164 | 17,057,182 |
| shared | 16,000 | `check-combined` | 2,323,583 | 16,281,941 |

The [consistency proof](../explicit/examples/consistency.xpr) has one closed
declaration. The benchmark constructs the second file from two declarations
and 24 proofs that each make two calls to earlier statements. The SHA-256
digests refer to the original XPR7 bytes before conversion.

- consistency `46fe3b3624a3a20b931ba7e49b6887698bd5643368f5919dbaac99e5cdcf0a96`
- shared `eca435b312abab68ca9643f8df575aede16066343f580022470d8d028175dd61`

## Apple M1 Pro, macOS

| Input | Command | Pair 1 (s) | Pair 2 | Pair 3 | Pair 4 | Pair 5 | Median (s) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| consistency | `check-small` | 15.427633 | 15.231937 | 15.459855 | 16.048817 | 15.389159 | 15.427633 |
| consistency | `check-combined` | 1.157643 | 1.197615 | 1.056279 | 1.124494 | 1.067983 | 1.124494 |
| shared | `check-small` | 0.495575 | 0.456181 | 0.508712 | 0.717239 | 0.475388 | 0.495575 |
| shared | `check-combined` | 0.471297 | 0.432900 | 0.533389 | 0.655293 | 0.424419 | 0.471297 |

## AMD Ryzen Threadripper PRO 3975WX, Linux

| Input | Command | Pair 1 (s) | Pair 2 | Pair 3 | Pair 4 | Pair 5 | Median (s) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| consistency | `check-small` | 19.709999 | 19.656959 | 19.445656 | 19.532550 | 19.474341 | 19.532550 |
| consistency | `check-combined` | 1.320935 | 1.291235 | 1.356645 | 1.321681 | 1.360206 | 1.321681 |
| shared | `check-small` | 0.566818 | 0.557377 | 0.567493 | 0.599523 | 0.619857 | 0.567493 |
| shared | `check-combined` | 0.525827 | 0.551727 | 0.591757 | 0.583763 | 0.587673 | 0.583763 |

On the consistency file the ratio of medians was 13.72 on the M1 Pro and
14.78 on the Threadripper. The shared file still needs the general radix
algorithm. Its ratios were 1.05 and 0.97, respectively. Five pairs give
little evidence of a stable wall-time improvement for this second input.
