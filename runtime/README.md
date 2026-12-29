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
| `check-combined` | Combined | 6,836,725 | 13,210,238 |

`check-small` uses the rules of `check` with a compact representation of
ports. The experimental `check-combined` reads one bit at a time, groups
consecutive bits in pairs and builds words with open tails. A one in any
upper half makes the checker keep all words at their full width. For the
consistency proof the reader can omit the upper 15 bits of each word and
defer two more zeros. The first and fifth words identify a single declaration,
so the checker closes each word at 13 bits. On the library path it restores
any deferred zeros.

The [reader](../inet/combined/README.md#queued-reads-and-ordered-word-banks)
can count ahead while a chain of readers consumes the bits. The checker
pairs adjacent words into an ordered tree, carrying an unmatched tree
forward at each level. A record walk passes the next field position
right to left while the current scan still fills its result wire.

In the [left-to-right word traversal](../inet/combined/README.md#parallel-word-traversal),
each leaf can scan its word while it waits for the preceding answer.
That answer selects which continuation to apply to the scan result.
A fork joins the two results in order. The network also streams
concatenations and overlaps the erasure of sibling subtrees. A copier
sends the first digit to both consumers and packs subsequent digits in
groups of three. A block of three zeros can select three left turns in
a trie in one interaction when the path is stored as a single agent.

For several declarations a stable radix pass groups the requests into
four buckets using two key bits at a time. A fork combines the even
buckets independently of the odd ones. If only one bit remains, the
pass uses two buckets. Replies from sibling subtrees join directly.
To supply serial bits, use `check-bits` or `check-combined-bits`.

## Loading the combined checker

[Cargo's build script](build.rs) reads the [combined JSON table](../inet/generated/combined_machine.json.gz)
and generates the embedded image under Cargo's output directory. It tracks
the table and the [shared format limits](src/tagged/limits.rs). Building the
runtime needs no separate packing step. The compressed image occupies
52,243 bytes.

The gzip stream contains a header with the serial interface and symbol
arities, followed by 1,739 wirings for 9,944 rules. The two input labels
are stored in increasing order, with the boundary ports permuted accordingly.
Each wire endpoint uses one byte. Codes 0 through 23 refer to input slots. Port k of output
agent i has code 24 + 13i + k, with port zero principal.

The wiring section gives the group size, replacement count, wire count and
ordered endpoint pairs for each group. The label section stores each
group by columns. The inputs come first, then one column per replacement
agent. In a group of n rules the label in row i and column j starts at
byte 2(jn + i) of that group's label block.

`CombinedChecker::load()` validates the first graph of each group. Later
rows must have the same total number of input auxiliaries and the same
arity at every replacement position. This preserves the set of ports.
The split between the two inputs varies in 167 groups, so each row is
compiled separately. The resulting checker can be reused. Each
`check(bits)` starts with a fresh graph.
`SerialMachine::check_combined(bits)` loads the checker for a single call.
`SerialMachine::from_combined_table()` reconstructs the full table for
inspection and for the standard backend when the tagged arena fills.

The combined commands start their internal timer after input conversion and
table loading, just before graph construction. The [benchmark](../inet/benchmark.py)
times each entire process.

## How the interpreter stores a wire

The [tagged interpreter](src/tagged.rs) uses one 32-bit word per auxiliary
port. If the opposite port is auxiliary, the word holds its address. If
it is principal, the high bit is set and the remaining bits hold a 10-bit
symbol and a 21-bit arena address. A nullary agent needs no arena space.

Joining two principals schedules a pair when their symbols have a rule.
A lookup in either order gives the same 64-bit descriptor. It records
the rule index, a wiring pattern and up to three output symbols. The index
has one row and one column per symbol. The combined checker has 609
symbols, so this array takes 609 × 609 × 8 = 2,967,048 bytes. The
interpreter reads any additional output symbols from the rule.

The embedded image supports up to 1,024 symbols. For an input too
large for the tagged arena, the combined checker reconstructs the table
for the [standard interpreter](src/small.rs), which stores one extra
word per agent for its symbol. If the arena fills during reduction,
the checker retries on the original bits. Only the completed reduction
contributes to the reported counts. For a table supplied separately,
`SerialMachine::check_small` also selects the standard interpreter
when there are more than 1,024 symbols.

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

The tests compare every packed rule against the JSON table, including
the interface, both input orders, compiled descriptors and all missing
rules. They also force the capacity fallback on accepted and rejected
streams. Verify both generated dispatchers and run the complete suite,
including the proof and a version with an altered rank. Omit `--check`
to regenerate both dispatchers.

```sh
python3 runtime/generate_dispatch.py --check
cargo test --release --locked --manifest-path runtime/Cargo.toml -j1 -- --include-ignored --test-threads=1
```

See the [exposition](../explicit/intnet-checker-exposition.pdf)
for the scope of the Rocq proofs, [measurements](../inet/measurements.md)
for wall times on both inputs and [interaction nets](../inet/README.md)
for table generation, tests and serial encoding.
