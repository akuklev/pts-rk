# Checking the internal-consistency proof

```sh
cd runtime/
cargo run --release --locked -- check ../explicit/examples/consistency.xpr
```

The checker prints `accept` and exits with code 0 on success.

Use `check-small` in place of `check` to run the same compact checker
with a smaller representation of the interaction net. Both commands
accept the proof in 69,386,717 rounds and 334,574,427 interactions.
[Section 10 of the exposition](../explicit/intnet-checker-exposition.pdf#page=9)
explains the 32-bit port representation and compares time and memory.
See also [the rule tables and tests](../inet/README.md).
