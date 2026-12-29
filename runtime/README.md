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
| `check-combined` | Combined | 10,944,160 | 16,761,519 |

`check-small` uses the rules of `check` with a compact representation of
ports. The experimental `check-combined` reads one bit at a time, groups
consecutive bits in pairs and builds words with open tails. A consumer
can start reading the first bit of a copy while the producer appends the
rest. The interaction net keeps full words if any upper half contains a one.
For several declarations a stable radix pass groups the requests into
four buckets using two key bits at a time. If only one bit remains,
the pass uses two buckets. Replies from sibling subtrees join directly.
To supply serial bits, use `check-bits` or `check-combined-bits`.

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

At table load time the tagged interpreter recognizes 174 wiring patterns,
including four that directly join two boundary wires. The standard
interpreter recognizes 94. A match fixes both input arities, all output
arities and every connection. The actual rule supplies the symbols of up
to seven replacement agents. An agent can reuse a cell of the same arity.
An auxiliary slot that stays in place remains a valid peer. If two moved
slots might point to one another, the interpreter uses general splicing
before making any edits. This also handles unrecognized patterns.

For 25 frequent patterns the tagged interpreter stays in the same
dispatch case while the next eligible pair uses that pattern. In a
round with several pairs it only takes pairs from the current queue. A
new pair waits for the next round. A sequence of rounds with one pair
each can run directly, counting each interaction and each round.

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
