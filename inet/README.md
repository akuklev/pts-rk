# Explicit PTS-rk interaction nets

The [Rust runtime](../runtime/src/serial.rs) embeds three interaction nets.
The [Rocq development](../theories/ExplicitPTS/research/RadixPhysicalVerification.v)
supplies the **compact** checker for files of theorems with global references
and the **tree** checker for one sequent with a context. The experimental
[combined checker](combined/README.md) uses the compact file format and
chooses between two paths inside the interaction net. Both file checkers
use the same XPR7 converter.

| Machine | Symbols | Rules | Maximum arity |
| --- | ---: | ---: | ---: |
| [Compact](generated/compact_machine.json.gz) | 740 | 8,761 | 12 |
| [Combined](generated/combined_machine.json.gz) | 609 | 9,944 | 8 |
| [Tree](generated/tree_machine.json.gz) | 4,455 | 13,002 | 12 |

## Run a check

Run these commands from the repository root. Cargo uses the checked-in
tables, so the build works without Rocq or OCaml. The [build script](../runtime/build.rs)
packs the combined rules for the executable. The loader validates one wiring
per group and compiles each labeling separately. Both orders of a pair
address the same replacement.

```sh
cargo build --release --locked --manifest-path runtime/Cargo.toml
checker=runtime/target/release/pts-rk-runtime
printf 'Explicit PTSrk Proof Certificate v7\n\0' | "$checker" check
"$checker" check-small explicit/examples/consistency.xpr
"$checker" check-combined explicit/examples/consistency.xpr
```

The first example encodes an empty theorem file. Its 24-bit serial form
can also be supplied directly.

```sh
printf '000111000000100000000000\n' | "$checker" check-bits
```

- `check` converts an [XPR7 certificate](../explicit/FORMAT.md) and runs the compact net.
- `check-small` runs the same XPR7 check using a compact in-memory representation of ports.
- `check-combined` uses the same port representation and the combined rule table.
- `convert` prints the compact serial stream as ASCII bits.
- `check-bits`, `check-combined-bits` and `check-tree-bits` take ASCII bits in stream order and ignore whitespace.

Each command reads a file or standard input. A check prints `accept` or
`reject` on stdout and statistics on stderr. The exit code is 0 for
acceptance or conversion, 1 for rejection, and 2 for input or execution
errors. The timer includes graph construction and reduction. It excludes
XPR7 conversion and table loading.

## Reference runs

The [serial tests](../runtime/tests/serial.rs) check the interaction and
round counts below. A round contracts the active pairs present at its
start. Newly formed pairs wait for the next round.

| Machine | Input | Verdict | Bits | Interactions | Rounds |
| --- | --- | --- | ---: | ---: | ---: |
| Compact | Empty file | Accept | 24 | 8,953 | 7,881 |
| Compact | Extra trailing bit | Reject | 25 | 122 | 122 |
| Compact | Nested use | Accept | 2,496 | 1,797,382 | 526,185 |
| Compact | Changed rank | Reject | 2,496 | 1,798,061 | 529,698 |
| Compact | Cast | Accept | 1,624 | 287,133 | 238,515 |
| Compact | Changed redex mark | Reject | 1,624 | 285,995 | 237,377 |
| Tree | 𝒰₀ ∶ 𝒰₀ | Accept | 160 | 18,816 | 18,816 |
| Tree | 𝒰₀ ∶ 𝒰₁ | Reject | 160 | 18,998 | 18,998 |

Both file checkers accepted [consistency.xpr](../explicit/examples/consistency.xpr)
(9,289 bytes, 731,880 serial bits). The compact machine took 334,574,427
interactions and 69,386,717 rounds. The combined machine took 13,210,238
interactions and 6,836,725 rounds. The [exposition](../explicit/intnet-checker-exposition.pdf)
explains how the interaction net checks this proof and a library of
shared statements. See the [benchmark record](measurements.md) for timings.

## Regenerate the tables

The extractor for the compact and tree tables uses the current checkout, including local edits under
`theories/`. It needs Bash, GNU Make, Python 3, gzip, tar and an OCaml
environment with Rocq, its standard library and Equations. Tested with
Rocq 9.2, rocq-stdlib 9.1, Equations 1.3.2 and OCaml 4.14.2 on macOS.

```sh
JOBS=1 ./inet/build.sh
python3 inet/combined/build.py
git diff --exit-code -- inet/generated
```

The build runs in a temporary directory. [qualify.py](qualify.py) expands
simple module aliases in the build copy to keep Rocq's module environments
small. [Extract.v](Extract.v) calls `RadixPhysicalVerification.compiled`
once per machine, sharing the resulting partition between the net and
its alphabet. The argument `1` selects a word-width multiplier of 2.

[RadixMinimizeExtraction.v](../theories/ExplicitPTS/research/RadixMinimizeExtraction.v)
provides OCaml indexes. [row_cache.ml](row_cache.ml) evaluates independent
rows in worker processes, then reads them in catalog order. The Rocq code
computes the rows, refines the partition and selects representatives.
For the compact checker it also discovers the symbols reachable by closure
from the serial interface, checks the proposed grouping and verifies the
dispatch index. The exported JSON lists the resulting rules explicitly.
[dump.ml](dump.ml) assigns IDs and enumerates every defined interaction.
[pack.py](pack.py) resolves local wire names and emits the graphs.
[Examples.v](Examples.v) checks the reference decisions for the four
[compact examples](generated/compact-examples.json).

The [combined generator](combined/README.md) then uses Python 3.10 or
later to join the two paths, validate the grouping and specialize short
paths. It also checks the parallel traversal and the final numbering
of the rules. It uses a checked-in intermediate compact export. See the
linked instructions for regenerating that input.

## Verify a checkout

```sh
python3 inet/verify.py
python3 inet/storage.py
python3 inet/combined/build.py --check --search
cargo test --release --locked --manifest-path runtime/Cargo.toml -- --include-ignored --test-threads=1
```

The Python check validates the serial interfaces, rule counts, pair order,
symbol references and wiring. Each port and boundary slot must occur exactly
once. The Rust tests cover all three machines, all streams through eight bits,
the Rocq examples, universe judgments and casts with a changed redex mark.

The [Rocq theorem](../theories/ExplicitPTS/research/RadixPhysicalVerification.v)
`same_trace` preserves the verdict, rounds and work of a source trace under
state minimization. For an input of n bits, `serial_verification` gives
linear parallel depth for the two original machines, O(n log n) work for compact
and O(n) work for tree. The Rust evaluator executes each round on one thread.

The combined checker sets ℓ = ⌈log₂(q + 2)⌉ for q words. It keeps 2ℓ bits per word if any high half contains a one.
Otherwise it can use ℓ bits, padded to odd width with one high zero when needed.
For a direct check, four words form one record. When the counter confirms
odd ℓ ≥ 9 and all values fit in ℓ − 2 bits, the reader can omit the top
two zeros of each low half. It waits for the two header tags before
committing to this width. The consistency certificate uses 13 bits.
Rocq proves that [width selection](../theories/ExplicitPTS/research/AdaptiveWidth.v)
and the [switch](../theories/ExplicitPTS/research/RadixSingleton.v) preserve the
Boolean decision on every stream. [Deferred word endings](../theories/ExplicitPTS/research/DeferredBank.v)
recover the exact bank. [DirectWidth](../theories/ExplicitPTS/research/DirectWidth.v)
proves that the shorter width covers record positions, that the tag test
commutes with shortening and that the guarded decision preserves acceptance.
The [ordered word bank](../theories/ExplicitPTS/research/OrderedBank.v)
preserves every word in order. With q positive, it has q − 1 forks and
height ⌈log₂ q⌉. Its one-active-pair constructor takes at most 9q + 3
interactions, including the empty case.
[Direct joins](../theories/ExplicitPTS/research/DirectJoin.v)
return a merged payload in one contact per fork in a binary traversal.
[Four-bucket partition](../theories/ExplicitPTS/research/RadixFour.v)
proves that the two-bit traversal preserves the complete result tree,
including key suffixes, the payloads and their order.
[Whole-word routing](../theories/ExplicitPTS/research/WordRelay.v) gives each reader the
nearest preceding writer. On well-sized records the replies agree in order
with the digit sweeps, including the case of a missing writer.
Rocq also gives [costs for synchronized erasure](../theories/ExplicitPTS/research/RadixEraseCosts.v).
The [finite checks](combined/README.md#classification-and-proof-boundary)
verify 125 join responses, compare 500 lookup trees, test 2,888 open graphs
and replay 10,157 and 11,122 rules at successive stages of digit packing.
The generator checks all 11,122 classifier cases. It compares 9,822 open
graphs with their implementations in one to three interactions and checks
the three ways to start the reader. The [parallel traversal](combined/README.md#parallel-word-traversal)
starts scanning a word while it waits for the preceding answer to select
its continuation. The generator compares 38 leaf cases, 1,014 small fork
cases and 338 concatenations on open graphs. On larger trees it compares
448 traversals and 224 erasures. The [block checks](combined/README.md#word-blocks-and-trie-paths)
include 387 block and trie reactions. The generator checks the paired
radix packets on all 256 pairs of bucket shapes and the constructor
codes on 721 replies. The [queued reader and bank checks](combined/README.md#queued-reads-and-ordered-word-banks)
exercise 668 reads and counter reactions, 34 forests, 1,344 record walks,
84 conversions and 12 entry calls. The generator verifies all 9,944
rules under the final numbering. Each symbol has at most eight auxiliary ports.
Each replacement has at most eight agents and 19 wires.
[EightPorts](../theories/ExplicitPTS/research/EightPorts.v) proves that the
field permutation and the numbered cut preserve the boundary connections.
An end-to-end Rocq proof for the physical combined table remains open.

[RuleImage](../theories/ExplicitPTS/research/RuleImage.v) verifies the byte
encoding, boundary ordering, column offsets, validity of shared wiring and
index arithmetic. The [optional storage tool](storage.md) also packs products
by columns, splits the lookup masks into seven stripes of varying widths
and verifies every ordered pair of symbols.

The generator builds dependencies with `-vos`, which skips opaque proof
bodies. Full proof checking is a separate Rocq build. The theorem concerns
the serial bitstream machine. The XPR7 converter, extraction support code,
JSON serialization and Rust evaluator are outside that proof.

## Serial encoding and table layout

The [record codec](../theories/ExplicitPTS/RecordCodec.v) uses four words
per prefix record. They give the opcode, payload, exclusive end position in
records and a final zero. For q words the width is 2 × ceil(log₂(q + 2))
bits, least significant bit first. An empty bitstream is rejected.

Each gzip file contains a JSON object with format `pts-rk-inet-v1`.
Symbol IDs are local indices into `symbols`. The `arity` field counts
auxiliary ports. The exporter uses the Rocq `positive` flag to list pairs
in positive then negative order. Rust looks up unordered symbol pairs.

A graph lists its symbol IDs in `agents` and undirected endpoint pairs
in `wires`. In an endpoint `[agent, port]`, port 0 is principal and
auxiliary ports start at 1. An endpoint `[-1, slot]` names a zero-based
boundary slot. For a rule, the slots list the first agent's auxiliaries
followed by the second agent's auxiliaries. A wire between slots forwards
the connection directly.

The controller's slot 0 is the public output. Slot 1 connects to the
first input agent. Each bit selects a unary agent from `input.digits`
whose auxiliary connects to the next principal. The nullary `input.end`
terminates the stream. After reduction the entire graph must match
`output.accept` or `output.reject`, a single nullary agent at the root.
