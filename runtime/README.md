# Checking the internal consistency proof

Run from the repository root with a release build.

```sh
cargo build --release --locked --manifest-path runtime/Cargo.toml
checker=runtime/target/release/pts-rk-runtime
"$checker" check-small explicit/examples/consistency.xpr
"$checker" check-combined explicit/examples/consistency.xpr
```

Both commands print `accept` and exit with code 0. Both store the ports of
an agent of arity *r* in *r* + 1 consecutive 32-bit words. The first word
holds the symbol. Each remaining word describes one auxiliary connection.

| Command | Interaction net | Rounds | Interactions |
| --- | --- | ---: | ---: |
| `check-small` | General | 69,386,717 | 334,574,427 |
| `check-combined` | Combined | 20,261,744 | 23,101,382 |

The original `check` command uses the same rules as `check-small` with
separate storage for agents and ports. The experimental `check-combined`
chooses an internal word width in the interaction net. It keeps full words
when any upper half contains a one. It recognizes a single closed
declaration by the first two record tags. For a file with several declarations it still checks
shared statements by radix sorting. To supply serial bits directly, use
`check-bits` or `check-combined-bits`.

The small interpreter recognizes 58 wiring patterns when loading rules.
It reuses equal-sized cells and can follow a sequence of one-pair rounds
directly. The counters still charge every interaction and round. Other
patterns use the general splicing code.
Run `python3 runtime/generate_dispatch.py --check` to verify the generated
Rust against the pattern definitions. Omit `--check` to regenerate it.

See the [exposition](../explicit/intnet-checker-exposition.pdf#page=7)
for the scope of the Rocq proofs, [measurements](../inet/measurements.md)
for wall times on both inputs and [interaction nets](../inet/README.md)
for table generation, tests and serial encoding.
