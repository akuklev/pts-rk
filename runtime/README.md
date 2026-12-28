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
| `check-combined` | Combined | 32,167,176 | 36,476,267 |

The original `check` command uses the same rules as `check-small` with
separate storage for agents and ports. The experimental `check-combined`
uses a different table. It recognizes a single closed declaration inside
the interaction net. For a file with several declarations it still checks
shared statements by radix sorting. To supply serial bits directly, use
`check-bits` or `check-combined-bits`.

See the [exposition](../explicit/intnet-checker-exposition.pdf#page=6)
for the scope of the Rocq proofs, [measurements](../inet/measurements.md)
for wall times on both inputs and [interaction nets](../inet/README.md)
for table generation, tests and serial encoding.
