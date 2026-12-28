# Combined interaction-net table

The experimental `check-combined` command takes the same serial encoding as
`check-small`. It loads [one table](../generated/combined_machine.json.gz).
The choice between a single closed judgment and a file of declarations
takes place inside that interaction net.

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
the prefix rules and replay all final interactions. The comparison uses
the complete uncompressed JSON. Filename and timestamp fields in gzip
headers can vary. The generator refuses to run with Python assertions
disabled.

| Stage | Symbols | Rules |
|---|---:|---:|
| Compact before final grouping | 4,494 | 11,735 |
| Reachable label closure of the two branches with dispatch and cleanup | 7,484 | 19,928 |
| Checked joint grouping | 760 | 9,385 |
| Unary specialization | 786 | 9,992 |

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
finds a sequence of 1 to 26 interactions of the preceding 760-symbol
machine with the same result. It fixes all external slots and compares
internal components up to agent numbering, including disconnected
components. This verifies a finite local simulation. It does not by
itself establish a bound on parallel depth.

Rocq proves [the source machine theorems](../../theories/ExplicitPTS/research/RadixPhysicalVerification.v),
[equality of the Boolean decisions for every bit stream](../../theories/ExplicitPTS/research/RadixSingleton.v)
and [the erasure cost recurrence on owned trees](../../theories/ExplicitPTS/research/RadixEraseCosts.v).
The combined table still needs an end-to-end proof connecting those results
to its reader and retagging rules, ownership and completion during erasure,
reachable active pairs after grouping and the schedule after specialization.
