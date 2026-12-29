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
the reader and replay each specialized rule before final grouping.
The comparison uses the complete uncompressed JSON. Filename and
timestamp fields in gzip headers can vary. The generator refuses to run
with Python assertions disabled.

| Stage | Symbols | Rules |
|---|---:|---:|
| Compact before final grouping | 4,494 | 11,735 |
| Reachable label closure of the two branches with dispatch and cleanup | 7,484 | 19,928 |
| Checked joint grouping | 760 | 9,385 |
| Port analysis of the union, projected onto the grouping | 760 | 9,226 |
| Width, reply and traversal rules | 807 | 9,411 |
| Direct joins, buffering and trie descent | 910 | 9,832 |
| Unary specialization | 918 | 10,476 |
| Paired reader | 1,007 | 10,735 |
| Port analysis of the resulting interaction net | 1,007 | 10,716 |
| Unary classifiers | 1,073 | 9,972 |
| Final grouping | 777 | 9,921 |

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

[joins.py](joins.py) connects sibling replies directly in partition and
radix request trees. A routed packet carries its payload, a return wire
and a two-bit mode encoded in its symbol. The high bit selects polarity.
Each child takes one bit of the parent mode, so the two replies recover
that mode when they meet. An ordinary join uses a negative left reply
with mode zero and an ordinary positive right reply. [check_joins.py](check_joins.py)
checks all 80 partition and 45 request combinations against the two-step
join on open graphs, including the payload order and boundary wiring.

## Specialization and proof boundary

[unary.py](unary.py) gives short paths of unary agents their own
symbols. These include triples of zero digits in both alphabets and
runs of saved frames. Each path exposes its first principal and last
auxiliary port. The generator enumerates every defined pair of exposed
heads, attaches the remaining paths, reduces internal active pairs and
packs the resulting paths again. The IDs are specific to these input
tables and this grouping.

[replay.py](replay.py) independently expands each of the 10,476 rules
and finds a sequence of 1 to 26 interactions of the 910-symbol machine
with the same result. It fixes all external slots and compares internal
components up to agent numbering, including disconnected components.
This finite local simulation leaves the parallel depth bound open.

After reader installation, port analysis discards 19 rules.
[dispatch.py](dispatch.py) shares a unary classifier among selected
negative controls. It forwards the positive partner's fields under a
code shared by symbols with the same arity and compatible replacements.
[check_dispatch.py](check_dispatch.py) checks the wrapper wiring and
matches all 8,609 one-step and 2,107 two-step replacements against the
unclassified rules. A final search groups compatible labels, preserving
the public interface and checking all replacements under the resulting map.

Rocq proves [the source machine theorems](../../theories/ExplicitPTS/research/RadixPhysicalVerification.v),
[equality of the Boolean decisions for every bit stream](../../theories/ExplicitPTS/research/RadixSingleton.v),
[the adaptive Boolean verdict and width bounds](../../theories/ExplicitPTS/research/AdaptiveWidth.v)
and [the erasure cost recurrence on owned trees](../../theories/ExplicitPTS/research/RadixEraseCosts.v).
[DeferredBank.v](../../theories/ExplicitPTS/research/DeferredBank.v) proves
exact bank selection on decoded words and serial agreement for every input.
[DirectJoin.v](../../theories/ExplicitPTS/research/DirectJoin.v) proves
delivery, a saving of one interaction per fork and no increase in rounds
for the abstract traversal. Connecting the physical rules to these models
remains open, including cleanup and workspace sizing. Further obligations
include the preconditions of the digit traversals, fused replies,
reachability after pruning and grouping, and the final schedule.
