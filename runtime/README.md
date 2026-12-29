# Checking the internal consistency proof

Run from the repository root with a release build.

```sh
cargo build --release --locked --manifest-path runtime/Cargo.toml
checker=runtime/target/release/pts-rk-runtime
"$checker" check-small explicit/examples/consistency.xpr
"$checker" check-combined explicit/examples/consistency.xpr
```

Both commands convert the same XPR7 certificate to 731,880 serial bits,
print `accept` and exit with code 0.

| Command | Interaction net | Rounds | Interactions |
| --- | --- | ---: | ---: |
| `check-small` | Compact | 69,386,717 | 334,574,427 |
| `check-combined` | Combined | 10,917,729 | 16,734,023 |

`check-small` uses the rules of `check` with a compact representation of
ports. The experimental `check-combined` reads one bit at a time, groups
consecutive bits in pairs and builds words with open tails. A consumer
can start reading the first bit of a copy while the producer appends the
rest. The interaction net keeps full words if any upper half contains a one.
For several declarations it groups requests by radix sorting and joins
replies from sibling subtrees directly. To supply serial bits, use
`check-bits` or `check-combined-bits`.

## How the interpreter stores a wire

The [tagged interpreter](src/tagged.rs) uses one 32-bit word per auxiliary
port. If the opposite port is auxiliary, the word holds its address. If
it is principal, the high bit is set and the remaining bits hold a 10-bit
symbol and a 21-bit arena address. A nullary agent needs no arena space.

Joining two principals schedules a pair when their symbols have a rule.
A lookup in either order gives the same 64-bit descriptor. It records
the rule index, a wiring pattern and up to three output symbols. Each
symbol has one row of 1,024 entries. The interpreter reads any additional
output symbols from the rule.

For more than 1,024 symbols or an input too large for the tagged arena,
both commands use the [standard interpreter](src/small.rs). It stores
one extra word per agent for its symbol. If the tagged arena fills during
reduction, the checker retries on the original bits with this interpreter.
Only the completed reduction contributes to the reported counts.

## Dispatch and tests

Both interpreters recognize the same 94 wiring patterns at table load
time. A match fixes both input arities, all output arities and every
connection. Specialized code handles up to seven replacement agents and
reuses cells of the same arity. Unrecognized patterns and moves that
could change a later boundary connection use general splicing. The
interpreter can follow a sequence of one-pair rounds directly, counting
every interaction and round.

Verify both generated dispatchers and run the complete suite, including
the proof and a version with an altered rank. Omit `--check` to regenerate
both dispatchers.

```sh
python3 runtime/generate_dispatch.py --check
cargo test --release --locked --manifest-path runtime/Cargo.toml -j1 -- --include-ignored --test-threads=1
```

See the [exposition](../explicit/intnet-checker-exposition.pdf)
for the scope of the Rocq proofs, [measurements](../inet/measurements.md)
for wall times on both inputs and [interaction nets](../inet/README.md)
for table generation, tests and serial encoding.
