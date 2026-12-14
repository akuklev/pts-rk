# Variable-width Nats in the explicit consistency certificate

This historical experiment compares XPR6 with the first-byte-prefix prototype e1. The current XPR7 format uses continuation bits at power-of-two byte positions. The timings below apply to the two experimental inputs.

The explicit certificate shrinks from **12,444 to 9,289 bytes**, saving **3,155 bytes (25.35%)**. It contains 3,155 Nat fields, including the entry count. The largest value is 13. Every field therefore shrinks from two bytes to one. The remaining 6,134 bytes occupy the same space in both files. The ordinary 1,930-byte subject and classifier remain the input to the elaborator. [Current format](../../FORMAT.md)

## Encoding

The first byte selects the total width. Its remaining low bits and all subsequent bytes form an unsigned big-endian value. The writer emits the shortest form.

| First-byte prefix | Bytes in field | Values emitted in this width |
|---|---:|---:|
| `0` | 1 | 0–127 |
| `10` | 2 | 128–16,383 |
| `110` | 4 | 16,384–2²⁹−1 |
| `111` | 8 | 2²⁹–2⁶¹−1 |

The experimental header ends in `e1`, which has the same length as `v6`. XPR6 supports values through 2⁶³−1. Representing that entire range with 128 single-byte values and additional two- and four-byte values requires a form longer than eight bytes. One option is to reserve `ff` followed by an eight-byte magnitude. None of the certificate’s fields would use that escape. The measurements below use the four widths in the table.

## Verification and timing

An independent parser converted the explicit certificate in both directions and recovered the original bytes exactly. The experimental Wasm elaborator independently generated the identical 9,289 bytes from the ordinary input. The original and experimental checkers on both runtimes accepted their respective consistency certificates and examples spanning all width boundaries. They rejected a damaged classifier and a truncated certificate.

| Warm operation | XPR6, µs | Compact, µs | Paired time change | Middle 50% of paired changes |
|---|---:|---:|---:|---:|
| Wasm check, preloaded | 332.3 | 330.6 | −0.59% | −1.20% to −0.17% |
| Wasm check, stdin interface | 338.6 | 338.8 | −0.13% | −1.04% to +0.30% |
| JVM check, stdin interface | 182.0 | 184.4 | +1.06% | −3.16% to +4.41% |
| Wasm elaborate, preloaded | 243.9 | 246.0 | +0.80% | +0.42% to +1.02% |

On an Apple M1 Pro, arm64, Darwin 27.2.0, using Node 20.2.0 (V8 11.3), JBR 25.0.3 with a 256 MiB heap, and WABT 1.0.39. Each fresh process warmed up both variants for 1,800 operations apiece. Each of 12 timed blocks comprised four batches of 180 operations in ABBA or BAAB order. The runtimes ran sequentially. There were three processes per Wasm operation and nine for the JVM. Streams read from memory. Timing covers complete checking or elaboration, excluding process startup, filesystem I/O and prior elaboration when checking. The two time columns are separate medians. The percentage is the median of within-block changes, which controls for drift. JVM process medians ranged from −6.54% to +7.27%. These timings characterize this certificate, whose fields all take the fast path. [Raw timings](timings.csv)

## Adopted XPR7 encoding

The consistency certificate also occupies 9,289 bytes with the adopted format because all its fields fit in one byte. Its ordinary input now occupies 1,360 bytes. The table above measures the earlier prototype. Two paired runs compared the production XPR6 and XPR7 preloaded Wasm checkers on the same Apple M1 Pro. The median within-block changes were +1.6% and −1.0%. The measurements showed no consistent timing penalty for this proof. Each module checked its own encoding of the same proof. Node 20.2.0 ran 1,000 warm-up checks per module followed by 16 alternating four-batch blocks of 150 checks per batch. [Measurements](v6-v7.json)

```sh
node explicit/experiments/nat-widths/compare-versions.mjs /path/to/XPR6/explicit explicit
```

## Reproduction

From the repository root, use the project's Kotlin/JDK and WABT toolchain, then run

```sh
export XPR6_PROJECT=/path/to/the/XPR6/explicit
make -C "$XPR6_PROJECT" kernels
bash explicit/experiments/nat-widths/run.sh
```

The runner prints the scratch directory containing both certificates, their checkers, the size report and all timing samples. Original certificate SHA-256 `de8d3002cf485609435b457e36259a91f1ed8f5d09a4f569226914e3c9434f2d`. Experimental certificate SHA-256 `3e8da2aa8397bbb7a008dfe80903fd836ca78e6f77d490a10da4054086b148ff`.
