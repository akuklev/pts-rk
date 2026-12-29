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
the reader, compare lookup results and replay every specialized rule.
They also check the wiring of the eight-port rules, the three entry
reactions, the parallel word traversal, the guard for shorter records,
word blocks, trie paths, packet joins and constructor replies. The last
check fixes every external wire while renumbering the interaction net.

The comparison uses the complete uncompressed JSON. Filename and
timestamp fields in gzip headers can vary. The generator refuses to run
with Python assertions disabled. The expected JSON SHA-256 is
`7507062f90d2ce2b7e60e2b250132637e4a7d243b0396d7a35d4966b62d0cf13`.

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
| Unary classifiers | 1,254 | 10,028 |
| Grouped labels | 604 | 9,822 |
| Field carriers and split replacements | 607 | 9,980 |
| Initial controller specialized on the first input agent | 608 | 9,983 |
| Split replacements with more than 19 wires | 609 | 9,999 |
| Removal of projected classifier pairs by allocation site | 609 | 9,959 |
| Parallel traversal, concatenation and erasure with private controls | 620 | 9,997 |
| Sharing traversal controls | 609 | 9,997 |
| Guarded record width | 619 | 10,021 |
| Word blocks and trie paths | 656 | 10,393 |
| Paired radix packets | 656 | 10,162 |
| Classifier for five controls | 656 | 10,143 |
| Binary constructor codes | 656 | 10,094 |
| Unary constructor codes | 656 | 9,994 |
| Queued pair reads and early counter disposal | 664 | 9,939 |
| Carrying the last subtree and passing record positions | 684 | 9,932 |
| Translating open word banks | 689 | 9,944 |
| Sharing private symbols and final numbering | 609 | 9,944 |

The final table has maximum auxiliary arity eight. Each interaction
creates at most eight agents with at most 26 auxiliary ports and
33 ports in all. A replacement has at most 19 wires. The symbol numbers
below refer to the indicated construction stages, before final numbering.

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

* If the scan finishes in this mode, the ordinary low width includes
  one high zero for even *ℓ* and no padding for odd *ℓ*. A direct
  check can sometimes use two fewer bits. Each short width is odd.
* On the first high one, restore the skipped zeros of the current word
  from its counter marks and retain the full width thereafter. Complete
  each queued tail with *ℓ* zeros. All words now have width 2*ℓ*.

[check_reader.py](check_reader.py) reduces the physical input graph up to
the prefix switch or rejection. An independent decoder checks every bit,
word boundary and padding digit, and the test checks for residual agents.
The 2,852 cases include all streams through ten bits, a sample at every
length through 512 bits, width transitions and a late switch to full
width with 16,383 words.

[direct_width.py](direct_width.py) uses the fact that four words make
a record. Even the exclusive end of the last record fits in *ℓ* − 2
bits when *ℓ* ≥ 2. At a middle pair of zeros the reader looks for
a triple counter mark followed by a further mark. This certifies odd
*ℓ* ≥ 9. If the next pair in the backwards scan ends in zero, the top
two bits of the low half are zero. The reader leaves a pending end in
their place. At least seven bits remain, enough to read both six-bit
tags on their respective words.

When every end is pending, the direct reply closes each word at *ℓ* − 2
bits. A library reply restores both zeros. Encountering an ordinary end
also forces restoration. The reader reverses the pending prefix as it
goes, so the prefix and the rest can then be completed independently.
On a high one it restores both zeros before filling in the high halves.
The generator checks the original roles of both modified entries,
11 counter probes, full-width recovery, all 30 nonempty queues through
length four and both dispatch replies at each length.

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
matches 7,033 direct and 3,802 coded reactions against the unclassified
rules. For all 287 triple cases it also expands unary spellings and checks
that both reactions reach the same open graph. A final search groups
compatible labels, preserving the public interface and checking all
replacements under the resulting map.

### Eight auxiliary ports and eight replacement agents

[narrow.py](narrow.py) treats wide agents and large replacement graphs
separately. It introduces three positive symbols. The first carries eight
fields. The other two initiate the next part of a large replacement. Each
of the three meets only its own receivers, so a receiver can reuse a
negative symbol of matching arity. The generator assigns distinct codes
within each set of receivers and excludes the public interface.

**Wide agents.** Seventeen symbols have more than eight auxiliary ports.
An agent of arity *k* keeps its first *k* − 8 auxiliaries and gains one
auxiliary connected to the principal port of the carrier. Its last eight
fields are now the eight auxiliaries of the carrier. In each of the 88
affected rules exactly one input is wide. The first interaction puts a
receiver on the carrier and routes the other fields to the receiver.
The next interaction has all the fields available. For example, with
input arities 10 and 3, the carrier supplies fields 2 through 9 and the
receiver supplies fields 0, 1, 10, 11 and 12. The generator permutes the
boundary slots in the replacement accordingly.

One input pair exposes 17 fields. Eight are on the carrier. Of the nine
others, two feed a binary constructor in the replacement. Build it in
the first interaction, then send its principal and the seven remaining
fields to the receiver.

**Large replacements.** When a rule creates more than eight agents,
defer a subset and use an active pair to build it. The first interaction
has space for six agents alongside that pair. Choose a subset that
minimizes the number of crossing wires, counting the external boundary
as part of the first graph. Require both parts to fit if possible.
Otherwise defer all but six agents and split the deferred part again.
Each crossing wire contributes one auxiliary to the active pair. The
receiver carries up to eight of them and the trigger carries at most
one. Identical deferred graphs share a rule.

[check_narrow.py](check_narrow.py) independently attaches carriers to
the inputs and outputs of each grouped rule and gives every boundary
wire a distinct number. It reduces the two input agents and follows
only the new carrier and trigger contacts. The entire result, including
disconnected components, must match the expected output up to internal
agent numbering. These 9,822 open graphs cover all 9,980 rules. Of the
graphs, 9,663 require one interaction, 132 require two and 27 require
three.

**First contact.** [entry.py](entry.py) replaces the initial controller
with one unary agent and three rules. The two digit rules expose the
seven-agent graph reached after one interaction, with the unread tail
and the result wire kept open. For an immediate end marker, the generator
reduces the closed input in 41 steps, checks that only the rejection
agent remains and uses that result directly. This handles a stream of
zero bits. An encoded empty library begins with a bit and therefore
enters through a digit rule.

### Limiting the wiring of a replacement

[wiring.py](wiring.py) splits the 35 replacements with more than 19 wires.
A cut leaves the external boundary on the first side. Suppose the two
sides contain *a* and *b* internal wires and *k* wires cross the cut.
The first interaction needs *a* + *k* + 1 wires, including the wire
joining the two new principals. The second needs *b* + *k*. Both
counts must fit the limit, and neither interaction can create more
than eight agents.

For example, the replacement for `46/297` has 23 wires. Keep three agents
and defer five. Five wires stay on the first side, ten on the second and
eight cross. Two agents with four auxiliaries each carry those crossings.
The first step uses 14 wires and the second uses 18.

Eleven cuts use six existing rules to build their deferred graphs.
The remaining cuts share 16 rules for one new positive symbol with
distinct negative partners. For each cut the generator contracts the
new pair and compares the resulting graph with the unsplit replacement,
keeping every external slot fixed.

The generator also repeats the allocation site analysis on the 11,122
pairs entering classification. It retains 11,074. To project those
pairs through a classifier, include the interaction with its wrapper
and the interaction between the code and the control. For a packed
triple, use the code for the exposed first digit. After grouping, 40
physical pairs lie outside this projection and can be dropped.

### Parallel word traversal

[traverse.py](traverse.py) starts scanning a leaf before its predecessor
has returned. The first leaf starts in a known state. At every other
leaf the preceding answer selects one of six states. All six start with
the same word scan, so the leaf can scan its digits or recognize padding
while it waits. Only the continuation needs the selected state.

At a fork, the left child's answer becomes the request to the right
child. The data in that answer goes to a constructor that will join
both children's results in order. To limit the number of simultaneous
scans, the controller delays the right child on the path to the first
leaf and at the first two fork levels of each right subtree opened
from that path. Below those levels both children can start together.

For example, consider a subtree below the delayed levels whose leaves
are *a*, *b*, *c* and *d* in order. The scan of *d* may finish before
that of *c*. The answer from *b* selects the continuation for *c*.
Only when *c* returns can *d* apply its own continuation.

**Concatenation.** At `17/426` and `17/427` the two producers build
words with open tails. The first tail leads to the second word and
the second tail to the suffix. A consumer can read the exposed prefix
while both producers run. The appender can pass a triple of zeros
as a single symbol.

**Erasure.** At `16/418` the left subtree is erased before the right
one starts. If the left child is itself a fork, its two children start
erasing together. A join waits for both replies. The two erasers
continue with control 418.

[check_traversal.py](check_traversal.py) checks the three tree entry
paths before label sharing. It computes the possible scan replies for
both digit alphabets (41 and 34 symbols) and checks that all six
continuations return an admissible answer. Open-graph comparisons
cover 38 leaf cases, 1,014 small fork cases and 338 concatenations.
To exercise forks below both delayed levels, the generator also
compares 448 traversals and 224 erasures across all ordered tree
shapes with five or six leaves.

These checks use private symbols for the eleven new controls.
Each then takes a nonpublic negative label of the right arity whose
positive partners are disjoint from those of the new control.

### Word blocks and trie paths

[word_blocks.py](word_blocks.py) specializes five copy sites. The first
digit is available to each consumer immediately. A nonempty tail starts
with a marker. Behind it a single agent carries three digits. The copier
buffers up to two digits and can retain three zeros for one extra step
to include a following end. A last group of one or two digits also
includes its end. Copying, erasing and appending have rules for whole
blocks. An ordinary consumer starts a decoder at the marker.

[trie_paths.py](trie_paths.py) represents a fork with an empty right
child by a unary agent. A second unary agent stands for three such forks.
A request for three left turns can descend the whole path and leave the
return wire for its replacement in one interaction. At a branch it takes
the first turn and passes the remaining turns on. A right insertion
makes the missing child explicit.

[check_blocks.py](check_blocks.py) checks the source alphabets of the
five copy sites and the trie entries. It expands each private symbol into
its digit or tree representation, including both outstanding copies
of a buffered prefix. It verifies 410 existing digit reactions and 387
block and trie reactions with the boundary fixed. For two erasure cases
it checks the child wire and supplies the child's reply.

### Radix packets and constructor codes

[packet_codes.py](packet_codes.py) splits the four buckets of a radix
pass into two packets for (0, 2) and (1, 3). Each packet has four shapes
according to which of its buckets are present. If both odd buckets are
empty, return just the even packet. Otherwise a wrapper carries both
packets. At a fork the two even packets join independently of the odd
ones. At the root join 0 with 1 and 2 with 3, then join the results.
The generator checks that the retired pairs have no other preimages
and tests all 256 pairs of shapes, 16 returns and four odd-bucket leaves.

Five controls share a classifier with 66 checked cases. Eleven binary
constructors use one common constructor carrying two fields and a
nullary tag. Twenty unary constructors use the same technique with one
field. A receiver can either consult the tag or use the shared response
and erase the tag. Binary erasure consumes the tag before starting the
two child erasers. The generator checks 187 binary and 534 unary replies.

### Queued reads and ordered word banks

[queued_reader.py](queued_reader.py) connects a chain of readers to the
counter. A chunk of five outstanding pairs issues three readers taking
one, two and two pairs, in that order. Each has three auxiliary wires
for the saved prefix, the unread input and the resulting prefix. The
counter can start on the next chunk before any of these readers finishes.
Each complete pair goes on the front of the saved prefix. A premature end
propagates a failure token to the boundary, even when the stream stops
between readers. At a legal end, splitting and disposal of the counters
can proceed independently. The generator checks the classified origins
of all affected pairs and compares 510 reads and 158 counter reactions
on open graphs.

[bank_walk.py](bank_walk.py) pairs adjacent trees at each level and
carries an unmatched tree forward. Only an empty bank has a blank root.
The generator identifies the nine entries to the three source walks
and checks their six images under both symbol maps. It retires 67 pairs
exclusive to the displaced controls, including their specialized digits.

Each digit alphabet uses the same eight position tokens. They form two
cycles of four positions for the two choices of fields to scan. A walk
goes from right to left. At a real leaf, the next position is known
before the scan finishes. The walk passes that token on with a wire to
the accumulator result. Another wire receives the rebuilt leaf. At
each of the top two levels, the last token from the right child releases
the left child. Below those levels both children can prepare their leaves
as soon as they encounter the fork.

The conversion between digit alphabets exposes the translated fork or
leaf with open child wires. At the top two levels a signal from the left
child starts the right one. Deeper forks launch both children, with the
signal following the right edge. Every real word has a first digit.
The empty root has its own reaction.

[check_bank_walk.py](check_bank_walk.py) constructs forests of zero through
33 leaves with a distinct word at each position. It compares 1,344 walks
and 84 conversions on open graphs, including the blank root, both digit
alphabets, single and repeated zero triples and all bracketings of two
through six leaves. Twelve further comparisons enter through the callers.

### Final numbering

[ordering.py](ordering.py) assigns each of the 80 private symbols a
nonpublic label of the same arity and polarity with disjoint partners.
It updates the partner sets after every assignment, favoring labels
that let negative symbols share lookup masks.

It then reads [ordering.json](ordering.json), applies
a permutation of the 609 symbols and reorders the replacement agents
in 80 rules. The numbering favors layouts supported by the runtime.
The consistency proof and two library examples supply frequencies
that guide only the choice of numbering. The verifier checks a
bijection on symbols and compares all 9,944 labelled replacement graphs,
including disconnected components, with each boundary position fixed.

### Proof boundary

Rocq proves [the source machine theorems](../../theories/ExplicitPTS/research/RadixPhysicalVerification.v),
[equality of the Boolean decisions for every bit stream](../../theories/ExplicitPTS/research/RadixSingleton.v),
[the adaptive Boolean verdict and width bounds](../../theories/ExplicitPTS/research/AdaptiveWidth.v)
and [the erasure cost recurrence on owned trees](../../theories/ExplicitPTS/research/RadixEraseCosts.v).
[DeferredBank.v](../../theories/ExplicitPTS/research/DeferredBank.v) proves
exact bank selection on decoded words and serial agreement for every input.
[DirectWidth.v](../../theories/ExplicitPTS/research/DirectWidth.v) proves
the record bound, commutation of tag rewriting with shortening, recovery
of the low halves and serial acceptance under the guarded choice of width.
The counter may decline to shorten a word even when it would fit.
[OrderedBank.v](../../theories/ExplicitPTS/research/OrderedBank.v) proves
the leaf order, height and fork count. It verifies wire use and constructs
the tree in at most 9q + 3 interactions from a chain of q words in the
one-active-pair model of NetWords.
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
[EightPorts.v](../../theories/ExplicitPTS/research/EightPorts.v) proves
recovery of every field after moving eight slots to a carrier. It also
proves that both sides of the cut fit when there are at most sixteen
crossings, and that joining the numbered ends restores the wire list up
to orientation and permutation.

Connecting the physical rules to these models remains open. This
includes the entry conditions for lookup, word and trie traversals,
cleanup, workspace sizing, reachability after pruning and grouping,
and the simulation of cuts during concurrent reductions. The proof
must also relate queued reads to the counter, justify the guarded choice
of width and show that the consumers of unequal-height branches implement
their folds even with open accumulators. Early scans, private representations,
concatenation and erasure also require simulation proofs. A bound for the
combined schedule is still needed.
