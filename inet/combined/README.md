# Combined interaction-net table

The experimental `check-combined` command takes the same serial encoding as
`check-small`. It loads [one table](../generated/combined_machine.json.gz).
The interaction net chooses the internal word width and checks either a
single closed judgment or a library of declarations. The sender supplies
only the serial stream.

## Reproduce the build

Run from the repository root with Python 3.10 or later. No third-party
packages are needed. The first command checks the committed table. The
second also reruns the grouping search. The third rebuilds a missing or
changed table.

```sh
python3 inet/combined/build.py --check
python3 inet/combined/build.py --check --search
python3 inet/combined/build.py
```

All three commands validate the inputs, check both symbol maps, exercise
the reader, compare lookup and traversal graphs, and replay every
specialized rule before final grouping.
The comparison uses the complete uncompressed JSON. Filename and
timestamp fields in gzip headers can vary. The generator refuses to run
with Python assertions disabled. The expected JSON SHA-256 is
`579dc6c6ee6e739b72b25d579ab23a290128042752ec6eb615b779ec04768937`.

| Stage | Symbols | Rules |
|---|---:|---:|
| Compact before final grouping | 4,494 | 11,735 |
| Reachable label closure of the two branches with dispatch and cleanup | 7,484 | 19,928 |
| Checked joint grouping | 760 | 9,385 |
| Port analysis of the union, projected onto the grouping | 760 | 9,226 |
| Width, reply and traversal rules | 807 | 9,411 |
| Direct joins, buffering and trie descent | 910 | 9,832 |
| Removal of projected pairs by allocation site | 910 | 9,490 |
| Pipelined word copying and trie routing | 919 | 9,511 |
| Unary specialization | 927 | 10,157 |
| Paired reader | 1,016 | 10,416 |
| Port analysis after reader installation | 1,016 | 10,379 |
| Whole-word lookup | 1,087 | 10,607 |
| Port analysis after lookup installation | 1,087 | 10,422 |
| Word constructors, four buckets and buffering | 1,146 | 10,788 |
| Unary specialization of library zeros | 1,147 | 11,122 |
| Unary classifiers | 1,250 | 10,199 |
| Final grouping | 609 | 9,998 |

The last table has maximum auxiliary arity 12 and at most 15 agents in
each replacement.

## Inputs and grouping

[initial.json.gz](initial.json.gz) is the finer compact table obtained
after restriction and minimization, before the compact grouping and
dispatch index. Its labels can be shared with the tree algorithm more
freely than the already grouped compact labels. To repeat that export,
use a **separate copy** of the repository. In [Extract.v](../Extract.v)
change the call in `export_checker` from
`RadixPhysicalVerification.compiled tree_mode 1` to
`RadixPhysicalVerification.initial_compilation tree_mode 1`.
Run `JOBS=1 bash inet/build.sh` in that copy, following the
[extraction instructions](../README.md#regenerate-the-tables). Back in
the original checkout, supply the exported file with
`--initial /path/to/copy/inet/generated/compact_machine.json.gz --check`.
The other inputs are the regular [compact](../generated/compact_machine.json.gz)
and [tree](../generated/tree_machine.json.gz) exports.

[combine.py](combine.py) infers the finer table's map onto the published
compact table by following the public symbols and all defined rules.
Every rule must preserve the layout of its wires and the images of its
agent labels. The map must cover all 740 symbols and 8,761 rules.

The generator launches child erasers together and waits for every reply.
It joins the two machines at the grouped-word reader. The switch tests
the low six bits of words 1 and 5 for 57 and 56. On a match, it substitutes
48 and 40, preserving both high parts. A short prefix or failed comparison
restores the original words. [check_prefix.py](check_prefix.py) checks
all 30 exits with distinct open ports for the uninspected data. These
cover five short word lists, a premature end or a wrong bit at each of
twelve positions, and success.

Starting from the input and outputs, close the label set under every
rule whose two labels are present. Number the remaining positive labels
first, then the negative ones, in original order within each polarity.
Entry *i* of [classes.txt](classes.txt), counting from zero, gives the
new symbol for label *i*. The generator checks polarity, arity, public
symbols and agreement of all replacements sharing a new pair. It also
recovers this map independently by the same propagation check used on
the finer compact table.

[search.py](search.py) reproduces the assignment. It first proposes
matches between labels with similar roles in the two tables. Each trial
propagates the constraints from overlapping rules. A conflict rolls
back the trial. The final passes prefer merges that remove several
rules and keep the partner sets of selected unary controls small.
The score and cutoffs guide the search only.

## Adaptive reader and traversals

[flow.py](flow.py) follows possible connections at each port of each
symbol. A positive principal can reach the negative principal at the
other end of a wire. When a rule becomes possible, its replacement adds
new paths. A boundary slot forwards the incoming connections of the
consumed auxiliary port and vice versa. The analysis propagates these
sets until no more rules become possible. It starts with arbitrary
serial input, including the end marker. The first pass retains 16,881
of the 19,928 rules in the union. Applying the class map to these pairs
leaves 9,226 distinct pairs. Keeping the two stages separate preserves
the distinctions between ports that share a label after grouping.

[sites.py](sites.py) distinguishes the positions of a symbol in different
replacement graphs. Each position has its own abstract ports, shared by
all invocations of the rule. A position contributes its auxiliary wires
to a rule boundary only when its principal can meet that rule's partner.
Propagating both polarities retains 15,994 pairs in the union, or 8,884
after projection. The generator keeps the other 342 projected pairs
until it has checked every join against its ordinary reference reaction.

[reader.py](reader.py) reads two successive bits into one of four
unary symbols. For *q* words the legal endpoint is *qℓ* pairs, where
*ℓ* is the bit length of *q* + 1. At each possible endpoint the reader
either stops or takes the next pair, so the counter need only retain
*ℓ* − 1 in chunks of up to seven. When the width increases, one extra
pair is due for every preceding word. A premature end triggers cleanup
and rejection.

At a legal endpoint the reader scans the saved pairs backwards, using
groups of three pairs where possible. Each high half comes first.
For odd *ℓ* the middle pair straddles the halves, so only its later
bit belongs to the high half. If the high half is all zero, the reader
keeps just the low half and queues its open tail. There is one word bank.

* If the scan finishes in this mode, close the tails with one high zero
  for even *ℓ* and no padding for odd *ℓ*. Each short word has odd width.
* On the first high one, restore the skipped zeros of the current word
  from its counter marks and retain the full width thereafter. Complete
  each queued tail with *ℓ* zeros. All words now have width 2*ℓ*.

[check_reader.py](check_reader.py) reduces the physical input graph up to
the prefix switch or rejection. An independent decoder checks every bit,
word boundary and padding digit, and the test checks for residual agents.
The 2,852 cases include all streams through ten bits, a sample at every
length through 512 bits, width transitions and a late switch to full
width with 16,383 words.

[adaptive.py](adaptive.py) uses the parity of the stored width to size
the radix workspace. It also fuses the return of a radix reply with
the next request or cleanup. [check_width.py](check_width.py) checks
36 grouped inputs and 12 workspace widths on open graphs and compares
ten word traversals against their source rules on five words each.

[spines.py](spines.py) separates the digit and radix uses of symbol 232.
Three radix copies and eight word traversals buffer up to two zeros,
flushing them at a one, a third zero or the terminator. A trie descent
rebuilds each fork on the way down. It retains the sibling and leaves
an open wire for the selected child.

[pipeline.py](pipeline.py) exposes the result tuple as soon as the
first digit arrives. A consumer can start reading a copy while its
producer fills the open tail. On a trie descent, each key digit creates
a routing agent. The next digit can then be read while the current agent
waits for its fork. At an absent subtree insertion builds a path and
lookup returns the empty subtree. [check_pipeline.py](check_pipeline.py)
compares 1,386 word graphs and 384 trie graphs with the source rules.
It keeps the external ports fixed, including untouched siblings, and
checks disconnected components too.

[joins.py](joins.py) connects sibling replies directly in partition and
radix request trees. A routed packet carries its payload, a return wire
and a two-bit mode encoded in its symbol. The high bit selects polarity.
Each child takes one bit of the parent mode, so the two replies recover
that mode when they meet. An ordinary join uses a negative left reply
with mode zero and an ordinary positive right reply. [check_joins.py](check_joins.py)
checks all 80 partition and 45 request combinations against the two-step
join on open graphs, including the payload order and boundary wiring.

## Specialization and whole-word lookup

[unary.py](unary.py) gives short paths of unary agents their own
symbols. These include triples of zero digits in three alphabets and
runs of saved frames. Each path exposes its first principal and last
auxiliary port. The generator enumerates every defined pair of exposed
heads, attaches the remaining paths, reduces internal active pairs and
packs the resulting paths again. The IDs are specific to these input
tables and this grouping.

[replay.py](replay.py) independently expands each of the 10,157 rules
and finds a sequence of 1 to 26 interactions of the 919-symbol machine
with the same result. It fixes all external slots and compares internal
components up to agent numbering, including disconnected components.
This finite local simulation leaves the parallel depth bound open.

After reader installation, port analysis discards 37 rules.
[fanout.py](fanout.py) then builds a circuit for whole-word lookup.
A write carries its address and reversed value. A query carries its
address and return key. The commands specify the address width followed
by the value width. The first address command after pair `71/272`
enters this circuit. The guard keeps unrelated uses of `71/404`
separate. A datum before the first address, even in a packed triple,
takes the ordinary single-bit path.

Each subtree returns a wire for its replies, an input if its first
leaf reads and an output if any leaf writes. This gives three cases.
A tree of queries has only the input. A tree beginning with a write
has only the output. A tree beginning with a query and containing a
write has both. The output always carries the rightmost write.

At a fork the right child's input takes the left child's output if
available, otherwise the incoming word. Duplicate a stream only when
two destinations need it. Erase unused words and wait for confirmation.
The root supplies a missing-writer marker and a value of all zeros.
An address counter, grouped in sevens with individual marks for the
remainder, travels down the tree. Each query compares its address with
the incoming address, reverses the value and prefixes the validity bit.
An absent writer or unequal address yields a zero payload.

[check_fanout.py](check_fanout.py) reduces 500 seeded random lookup
trees with both rule sets and compares the complete normal forms,
including a check for residual agents. Port analysis discards 185
rules after installing the lookup circuit.

## Stable four-way passes

[passes.py](passes.py) uses the unary counter at the radix entry. A single
remaining mark selects the binary pass. With at least two marks, consume
two and traverse the tree once. The low bit plus twice the next bit gives
the bucket, with zero for each missing bit. A four-bit mask records which
buckets have data. Its packet carries one subtree per set bit, in bucket
order. A fork combines corresponding subtrees from left to right and
omits empty children. At the root, join buckets 0 and 1, join 2 and 3,
then join the two results. Resume with the remaining counter.

The same module emits a word constructor as soon as its output wires are
available. A single traversal can fill several copies with independent
suffixes, or one forward and one reversed copy. Selected copies and
accumulators delay up to two zeros. A third zero produces a triple, and
any other symbol flushes the pending zeros. The second unary specialization
packs this triple. The replay checks all 11,122 resulting rules in one to
four interactions each.

[check_passes.py](check_passes.py) traces 17 entry pairs to their preimages
in the original union and checks three relay interfaces. The input of
58/662 is a binary word, but 56/662 also has a mixed-alphabet preimage
and keeps its ordinary scan. The tests compare 2,888 complete graphs
before and after the word and partition transformations. Each payload has
a distinct open port in the randomized sort cases, so the comparison
checks the order of tied records too.

## Classification and proof boundary

[dispatch.py](dispatch.py) shares a unary classifier among selected
negative controls. It forwards the positive partner's fields under a
code shared by symbols with the same arity and compatible replacements.
For a triple of identical digits it sends the code for the first digit
and leaves the remaining two on the input tail.
[check_dispatch.py](check_dispatch.py) checks the wrapper wiring and
matches 7,480 direct and 3,372 coded reactions against the unclassified
rules. For all 270 triple cases it also expands unary spellings and checks
that both reactions reach the same open graph. A final search groups
compatible labels, preserving the public interface and checking all
replacements under the resulting map.

Rocq proves [the source machine theorems](../../theories/ExplicitPTS/research/RadixPhysicalVerification.v),
[equality of the Boolean decisions for every bit stream](../../theories/ExplicitPTS/research/RadixSingleton.v),
[the adaptive Boolean verdict and width bounds](../../theories/ExplicitPTS/research/AdaptiveWidth.v)
and [the erasure cost recurrence on owned trees](../../theories/ExplicitPTS/research/RadixEraseCosts.v).
[DeferredBank.v](../../theories/ExplicitPTS/research/DeferredBank.v) proves
exact bank selection on decoded words and serial agreement for every input.
[DirectJoin.v](../../theories/ExplicitPTS/research/DirectJoin.v) proves
delivery, a saving of one interaction per fork and no increase in rounds
for the abstract traversal.
[WordRelay.v](../../theories/ExplicitPTS/research/WordRelay.v) proves
that whole-word routing preserves the ordered replies of the bit sweeps
on correctly sized rows. It also relates the answers on sorted input
to predecessor lookup.
[RadixFour.v](../../theories/ExplicitPTS/research/RadixFour.v) proves
that the four-bucket pass preserves the exact tree of two binary passes
and that the resulting sort is stable.
Connecting the physical rules to these models
remains open. This includes the entry conditions for lookup, the word
and trie traversals, cleanup, workspace sizing, reachability after
pruning and grouping, and the final schedule.
