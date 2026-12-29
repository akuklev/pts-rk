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
| Adaptive reader, reply and traversal rules | 807 | 9,411 |
| Unary specialization | 833 | 10,020 |
| Port analysis of specialized rules | 833 | 9,994 |
| Final grouping | 760 | 9,994 |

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

[adaptive.py](adaptive.py) splits the external width counter into two
equal halves. It processes the saved stream in reverse order, building
two lists of words. One list retains each full word. The other keeps its
low half with an extra high zero if the half-width is even. A single set
bit in any high half selects the full list for the entire file. The
reader erases the unused list and waits for completion before starting
the prefix switch.

Each short word now has odd width, and each full word has even width.
The radix workspace counter reads this parity after skipping three
fixed bits. It produces one tick per bit in the short case or one per
two bits in the full case. The return traversal restores the original
word and builds the workspace.

A radix reply can travel down the same tree that gathers the next
request or performs final cleanup. Private controls combine the two
actions at each fork and leaf. Eight word traversals construct one or
two outputs by keeping each head and unfinished tail on separate
wires. Two other traversals return their input directly.

[check_width.py](check_width.py) exercises 36 grouped inputs, including
high bits in the first, middle or last word. On open graphs it checks the
bank at the prefix switch and verifies the absence of residual agents.
It also checks 12 workspace widths and compares each of the ten word
traversals against its source rules on five words.

## Specialization and proof boundary

[unary.py](unary.py) gives short paths of unary agents their own
symbols. For example, a run of five copies of symbol 63 can be
represented by a single unary agent. Its original first principal and
last auxiliary ports remain exposed. The generator enumerates every
defined pair of exposed heads, attaches the remaining paths, reduces
internal active pairs and packs the resulting paths again. The IDs of
the interface, erasers and unary patterns are specific to these input
tables and this grouping.

[replay.py](replay.py) independently expands each new interaction and
finds a sequence of 1 to 26 interactions of the preceding 807-symbol
machine with the same result. It fixes all external slots and compares
internal components up to agent numbering, including disconnected
components. This verifies a finite local simulation. It does not by
itself establish a bound on parallel depth.

Port analysis then discards 26 of these 10,020 rules. A final search
groups compatible labels, preserving the public interface and checking
all replacements under the resulting map. This last pass changes the
number of symbols while retaining all 9,994 remaining pairs.

Rocq proves [the source machine theorems](../../theories/ExplicitPTS/research/RadixPhysicalVerification.v),
[equality of the Boolean decisions for every bit stream](../../theories/ExplicitPTS/research/RadixSingleton.v),
[the adaptive Boolean verdict and width bounds](../../theories/ExplicitPTS/research/AdaptiveWidth.v)
and [the erasure cost recurrence on owned trees](../../theories/ExplicitPTS/research/RadixEraseCosts.v).
The physical table still needs a proof relating the reader to the
adaptive decision, including cleanup and workspace sizing. Further
obligations include the preconditions of the digit traversals, fused
replies, reachability after pruning and grouping, and the final schedule.
