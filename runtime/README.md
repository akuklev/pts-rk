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
| `check-combined` | Combined | 14,989,754 | 16,798,032 |

The original `check` command uses the same rules as `check-small` with
separate storage for agents and ports. The experimental `check-combined`
reads one bit at a time, stores consecutive bits in pairs and builds words
with open tails. It keeps full words if any upper half contains a one. The
first two record tags identify a single closed declaration. For several
declarations the interaction net groups requests by radix sorting and
joins replies from sibling subtrees directly. To supply serial bits, use
`check-bits` or `check-combined-bits`.

The small interpreter recognizes 94 wiring patterns at table load time.
A pattern fixes the input and output arities and every connection. The
rule supplies the actual labels. The interpreter stores up to three labels
in the dispatch word and reads any others from the rule. Specialized code
handles replacements with up to seven agents, reuses equal-sized cells
and shares one allocation routine per arity. Larger replacements and
unrecognized patterns use the general splicing code. The interpreter can
follow a sequence of one-pair rounds directly. Its counters still charge
every interaction and round.

Run `python3 runtime/generate_dispatch.py --check` to verify the generated
Rust against the pattern definitions. Omit `--check` to regenerate it.

See the [exposition](../explicit/intnet-checker-exposition.pdf)
for the scope of the Rocq proofs, [measurements](../inet/measurements.md)
for wall times on both inputs and [interaction nets](../inet/README.md)
for table generation, tests and serial encoding.
