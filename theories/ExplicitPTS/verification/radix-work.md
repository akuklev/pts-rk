# A fixed radix schedule with tight work \(\Theta(n\log n)\)

The [main paper](../../../explicit/Explicit_PTSrk.pdf) uses stable radix sorting on ordered binary trees. The stream has one accessible head and contains \(n\) bits. At admissible lengths, \(n=bq\ell\), where \(q\) is the decoded word count, \(b\) is fixed and \(\ell=\lceil\log_2(q+2)\rceil\).

## Partitioning records by a bit

Each leaf carries a payload and a private key cursor. A fork partitions its two children concurrently and joins their zero outputs in order, then their one outputs. Joining a pair of nonempty trees makes one fork. Joining an empty tree forwards its partner. At the root, concatenate the zeros and ones. This preserves order within each bucket. Each bucket has height at most the input height, since the nonempty outputs of two children need at most one fork between them. The final join increases height by at most one. A full nonempty tree with \(K\) leaves has \(K-1\) internal nodes. The physical pass performs at most \(5K+3\) interactions in at most \(3h+4\) rounds on an input tree of height \(h\). [Partition](../research/RadixPartition.v) · [Local pass](../research/RadixInteraction.v) · [Ordinary port-graph trace](../research/RadixPorts.v)

## Sorting, reads and scans

For a fixed \(\Theta(\ell)\)-bit key, run the partition from the least to the most significant bit. After \(j\) passes the leaves are stably sorted by the bottom \(j\) bits. A private key cursor at the leaf exposes the next bit in constant work. Constructing this cursor, including copying and padding a key for the sort, costs \(O(\ell)\) per leaf once. Fixed-length tuples occupy \(O(\ell)\) bits in total. Sorting \(K\) records costs \(O((K+1)\ell)\) interactions. Starting from height \(h\), one sort takes \(O(\ell(h+\ell+1))\) rounds. Over \(O(\ell)\) sorts the height grows by at most \(O(\ell^2)\).

A parallel prefix scan traverses the ordered tree upwards and downwards. Adding bounded integers, comparing keys or copying a value at a branch costs \(O(\ell)\). The scan therefore also costs \(O((K+1)\ell)\). Batched reads use a sort on addresses, a scan to copy each value to its requesters, and a sort on requester IDs to return replies. Each stage uses finite local instructions for tagged leaves, structural traversal and bit arithmetic. Adjacent-key equality and transition counts assign consecutive exact names after sorting.

## Traversals with preallocated results

[Copying](../research/RadixOperandCopy.v) allocates both result roots at entry. [Numbering](../research/RadixOperandOwner.v) prepares one root after assigning the current number. The [private wires](../research/RadixReturnSlots.v) for the next field are innermost. The child return connects the result to those wires and starts the next child or returns the parent. [Installation](../research/RadixBackendWire.v) transports the proof through the enclosing machines. Forwarding a linear wire preserves the number of agents by [equivalent_size](../research/RadixPositiveSpace.v).

The [exact cost theorems](../research/RadixReturnCosts.v) give \(2a-1\) rounds and interactions to copy a drawing of \(a\) agents. Numbering \(r\) nodes uses \((2w+4)r-1\) of each, provided the starting number plus \(r\) is at most \(2^w\). The two local return families now have two rules each, down from 1,920 and 1,280 before global minimization. A node with \(k\) children emits \(2k+5\) agents in the copy entry and returns, and \(2k+2\) in the numbering step after the counter and its returns. These totals match the previous schedule. At most six extra agents per suspended copy and four per suspended numbering step can be live at once. The bounds count agents. Byte allocation depends on the implementation.

## Preparing two child requests together

A cut at 13 in a block of width 8 gives halves \([8,12)\) and \([12,16)\). In view 2, the group is 3. The [write](../research/RadixScatterNextDonor.v) for the piece from 12 to 13 and the [request](../research/RadixScatterNextProbe.v) for the right half start at the same address. In wire order their keys are `0 00110 11000` and `1 00110 11000`. The [worked example](../../../explicit/intnet-checker-exposition.pdf#page=5) follows the second request to its fallback in the view because the write ends before 16.

For width \(2^k\), where \(0<k\le f\), the stride \(2^{k-1}\) has one set bit. The [coordinate reader](../research/RadixScatterNextGeoPorts.v) clears the low position bits up to and including that bit, then copies the rest. The proof `mask_stride` includes \(k=1\) and \(k=f\). Reading the stride and position and returning five digits at each column takes \(3f+2\) rounds and as many interactions. Each return supplies one bit each of stride, position, start, middle and end.

The [parent](../research/RadixScatterNextEmit.v) prepares the two fallback instructions together. The view identifier determines the group, shifting the block number gives both child numbers, and the endpoints supply two starts and two bounds. Row \(j\) gets return addresses \(2j\) and \(2j+1\). With \(f\)-bit fields and \(h\)-bit row indices the parent takes \(18f+2h+20\) rounds and interactions, down from \(27f+2h+33\). When \(h\le f\), the saving for this operation exceeds 31%.

The [trace from Raw to Banks](../research/RadixScatterNextRender.v) includes an additional five steps per parent to traverse the rows. For \(d\) source rows including the sentinel and \(p\) parent rows, multiply the first two costs by \(d\) and \(p\), respectively, then add the fixed cost once.

| Schedule | Source row | Parent row | Per batch overhead |
| --- | ---: | ---: | ---: |
| Rebuild positions | \(12f+18\) | \(34f+2h+47\) | 5 |
| Build separate requests on groups | \(9f+13\) | \(27f+2h+38\) | 5 |
| Prepare both requests together | \(9f+13\) | \(18f+2h+25\) | 5 |

The [savings proof](../research/RadixScatterNextSavings.v) computes the two example keys and proves the difference of \((9f+13)p\) against the preceding schedule. It retains the comparison with the first schedule for all admissible batches. These comparisons concern the preparation stage alone.

### Translating a position

For a piece \([L,H)\) with capped source start \(S\), each column of the write contains a bit of \(H\), a bit of \(S-L\) and the outgoing borrow. This takes the original \(3f\) bits. A matching predecessor establishes \(L\le P\) for the requested interval \([P,E)\). The [reader](../research/RadixScatterNextAffinePorts.v) compares \(H\) with \(E\) while adding the displacement to \(P\). A carry cancels a final borrow. A carry without a borrow or an excessive low word selects the cap. The [arithmetic](../research/RadixScatterNextAffine.v) and [group lookup](../research/RadixScatterNextMultiPiece.v) prove the result. The [four-bit examples](../research/RadixScatterNextAffineRows.v) cover cancellation, overflow and the fallback to a block in the view.

### Limiting auxiliary arity

The [slice builder](../research/RadixSliceRows.v) assembles the endpoint pair and a token list cell before translating the identifier. The [index](../research/RadixIndexSocket.v) distributes fourteen fields across an existing pair of agents with twelve and two auxiliary ports. The saved store follows the existing return wires. The [cleanup step](../research/RadixCompactHandoffRun.v) queues twelve tables behind three more while retaining the same cost for draining them. These changes add no interactions. At multiplier two, only one positive and two negative symbols in the grouped table have arity twelve. This is a measurement of the extracted checker. Minimal arity remains open.

## Generating the compact checker

The [serial interface](../research/RadixPhysicalVerification.v) contributes the symbols in the empty input, the input 01 and the two answers. Each further bit prepends one unary agent of a kind already present. The proof of `compact_public` covers every stream. No length or decoding condition is needed.

[Generation](../research/RadixGenerate.v) starts with these symbols. Each batch tests the new positive labels against all known negatives and the earlier positives against the new negatives. The two sets of pairs are disjoint. The next batch contains just the previously unseen symbols in the resulting graphs. The original finite catalog proves termination. The extracted loop takes no enumeration or numerical fuel. The theorem `compact_closure` characterizes the result as the least set containing the interface and closed under rule outputs. Members of this set need not all occur in a run. The [example](../research/RadixGenerateExamples.v) requires both directions of pairing across batches and leaves out a symbol that would need itself to appear.

[Restriction](../research/RadixRestriction.v) preserves rule polarity, arity, boundary wiring and the bound on replacement size. The [path proof](../research/RadixClosedPath.v) uses the single occurrence of a forwarded wire to preserve the set of labels in both directions. Each simultaneous scan retains all its interactions and all its blocked pairs. Only then does the compiler apply [partition refinement](../research/RadixMinimize.v). This gives the coarsest grouping that also preserves every missing rule.

### Sharing rules on paths to one answer

A pair of opposite principals without a rule would stay connected forever. Every input to the compact checker, including malformed data, has a path ending with a single answer on the external wire. [The path proof](../research/RadixLivePath.v) propagates a wire colouring backwards from that answer. Each skipped equation stays inactive when we rename symbols and preserve all defined rules, even if some missing pairs acquire rules. The proof covers simultaneous scans and both directions of wire forwarding. It makes no claim about arbitrary stuck graphs.

The [proposal](../research/RadixPackingPlan.v) names one group per symbol of the refined alphabet in compiler order. The name is the zero-based index of the group's first member. The offline search tries private symbols with the same polarity and arity. If two defined entries collide, their wiring must agree and their corresponding output labels must merge too. A conflict rolls back the trial.

A positive row with many different replacements can force many negative columns to stay distinct. The search therefore skips a merge if it would increase a row's number of partners past 249. Rows already above this threshold can keep their existing partners. The search tries negative symbols before positive ones in each of three passes, starting with the largest partner sets. The passes require savings of at least three, one and zero duplicate cells respectively. The cutoff and search order are heuristics. Neither is used when reading a certificate.

The [Rocq check](../research/RadixPacking.v) independently verifies the interface and every defined entry. Each shared key receives a renamed graph from an actual rule, even when the representatives themselves have no rule. All other witnesses must agree on every constructor, label, boundary index and private wire. Erasure is a defined rule. The [examples](../research/RadixPackingExamples.v) exercise a missing representative, conflicting erasure, crossed wires and a public alias.

In [RadixPhysicalVerification](../research/RadixPhysicalVerification.v), `pack` checks the proposal against the actual alphabet and rules before installing it. A length mismatch or failed check keeps the previous compilation. The theorem `packed_ok` holds for any proposal. The compact branch uses this step after refinement. The tree endpoint is unchanged. The theorems `same_trace` and `serial_verification` preserve the verdict and the exact numbers of rounds and interactions.

### Measured table sizes

The comparison uses multiplier 2, corresponding to Rocq parameter 1. Starting with eight public symbols, the generator discovers 3,241 positive and 12,359 negative symbols and tests 40,055,519 pairs. Strict refinement leaves 1,098 positive and 3,396 negative symbols. The grouping check visits their 3,728,808 pairs once.

| Metric | Separate requests | Paired requests |
| --- | ---: | ---: |
| Generated symbols | 17,351 | 15,600 |
| Generated rules | 128,202 | 125,096 |
| Symbols after strict refinement | 4,767 | 4,494 |
| Rules after strict refinement | 12,271 | 11,735 |
| Positive rows after grouping | 151 | 150 |
| Negative columns after grouping | 745 | 590 |
| Symbols after grouping | 896 | 740 |
| Bits per consecutive symbol code | 10 | 10 |
| Cells in a rectangular table | 112,495 | 88,500 |
| Defined rules after grouping | 9,255 | 8,761 |
| Distinct replacement graphs | 4,778 | 4,477 |
| Wiring patterns with symbol names erased | 899 | 903 |
| Maximum auxiliary arity | 16 | 12 |
| Maximum agents in a replacement | 17 | 15 |
| Agents summed over all rules | 22,714 | 21,123 |
| Agents summed over distinct replacements | 12,966 | 11,555 |
| Index bytes | 42,414 | 41,392 |

A wiring pattern keeps the graph constructors, private and external wires, port order and arities of the outputs. The new checker has four more patterns and 301 fewer distinct labelled replacements. The comparison includes the new wiring, paired requests, displacement arithmetic and a fresh search for groups and offsets. All eight public symbols stay distinct. The maximum row degree after grouping is 249. Dense codes number the final groups consecutively even when the representative indices are larger. Minimality of this grouping remains open.

For historical comparison, the [December 25](https://github.com/akuklev/pts-rk/commit/437be6c45b92657401d390ed9a6600d190159270) full catalog had 132,048 symbols and 474,129 rules, or 11,605 symbols and 31,350 rules after refinement. With private return wires and the previous reader, the full catalog had 100,068 symbols and 461,345 rules, or 10,996 symbols and 30,741 rules after refinement.

### Finding a rule by adding an offset

The [dispatch plan](../research/RadixDispatchPlan.v) numbers the rows from 0 to 149 and the columns from 150 to 739. Place columns in decreasing order of partner count, breaking ties in catalog order. For each column, mark the row codes with a rule. Slide this pattern to the first nonnegative offset where none of its marks meets an occupied slot. Reserve just the marks. At run time, add the row code to the column offset and check that the slot belongs to that column.

To choose the row order offline, start with the reverse of the same ordering by partner count and catalog position. Try 1,200 pairs of distinct rows drawn with Python’s `random.Random(1).sample`. Keep a swap only if placing the columns again needs fewer slots. The resulting order and offsets are fixed before verification.

The [worked example](../research/RadixDispatchExamples.v) has two different pairs reaching slot 2. Only one can fire. The [Rocq check](../research/RadixDispatch.v) verifies the code ranges for polarity and compares all 88,500 cells with the grouped table, down to private wires, erasures and missing rules. The correspondence between symbols and codes is proved for any order. The theorem `exact_lookup` covers every ordered pair. [Installation](../research/RadixPhysicalVerification.v) runs once before reading the stream. If validation fails, the whole incoming checker stays in use. The theorem `dispatch_ok` connects this step to `same_trace` and `serial_verification`.

The [optional OCaml representation](../research/RadixMinimizeExtraction.v) stores each column offset in two bytes. Each four-byte slot holds its owner above a 13-bit index into the 4,477 shared replacement graphs. Zero denotes a vacant slot because all column codes are positive integers. The largest offset is 9,903, so 10,053 slots suffice even for a missing rule at row 149.

| Index component | Entries | Bytes per entry | Bytes |
| --- | ---: | ---: | ---: |
| Column offsets | 590 | 2 | 1,180 |
| Tagged slots | 10,053 | 4 | 40,212 |
| Combined index | | | 41,392 |
| Rectangular index for comparison | 88,500 | 2 | 177,000 |

These figures count the index payload alone. They exclude graphs, symbol conversion, runtime headers and compilation data. Rocq proves lookup and trace preservation with its own finite vectors. The byte operations in the OCaml extraction directives are tested separately.

### Running the internal consistency certificate

The original measurements use the Rust [runtime at 21fba5cdc](https://github.com/akuklev/pts-rk/tree/21fba5cdc4277440820608ffa76810db84073aab/runtime) with the table above. That revision expects external tables at compile time. The local driver opens a gzip file at run time and uses the original XPR7 reader, serial input constructor, reduction engine and counters. The runtime validates each replacement and requires the final net to contain just one verdict attached to the output.

| Input | Serial bits | Parallel rounds | Interactions | Verdict |
| --- | ---: | ---: | ---: | --- |
| Nested application | 2,496 | 526,185 | 1,797,382 | Accept |
| Changed result rank | 2,496 | 529,698 | 1,798,061 | Reject |
| [Internal consistency](../../../explicit/examples/consistency.xpr) | 731,880 | 69,386,717 | 334,574,427 | Accept |

The first two files are the nested examples in [the conversion tests](https://github.com/akuklev/pts-rk/blob/21fba5cdc4277440820608ffa76810db84073aab/runtime/tests/xpr7.rs). The third has 9,289 bytes in XPR7. The converter emits 6,099 records including the library nodes. Each record has four words of 30 bits. The SHA-256 of the `convert` output including the final newline is `113f8067368ddf15a9943e43b23492a2ede529f9c7de986fb936a9808e350a34`.

The input to the runtime is an export of the dispatched machine in `pts-rk-inet-v1` format. Positive auxiliary ports precede negative ports on the rule boundary. The controller exposes the output and the stream head. The uncompressed table used for the measurement has SHA-256 `20a387db2b5803667a256e0724ad4ae7909c100fa320af96e28333ba28a983f9`. An independent export from the strict cells, grouping and code order gave identical bytes. The [checked-in table](../../../inet/generated/compact_machine.json.gz) uses the upstream serializer and its own numbering of the same symbols. Its uncompressed SHA-256 is `32694919727311bccc28ad48bca0cb1509d36806fa3049c2149b728e5d0fa2b5`. The table includes graph wiring and uses a different representation from the OCaml index. Both `check` and `check-small` in the [Rust runtime](../../../runtime/README.md) use this table. Both reproduced the verdict and the exact round and interaction counts for the consistency certificate. The measured counts come from the Rust engine. Rocq verifies the serial interaction net and the preservation of its trace through compilation. The exporter, byte converter, runtime and elapsed time are outside that proof.

### Combined checker

The [new measurements](../../../inet/measurements.md) use the same compact storage for both tables. The combined checker selects a direct path for one closed declaration, synchronizes erasure and specializes short unary paths. Rocq verifies [equality of serial decisions](../research/RadixSingleton.v) and [the erasure cost recurrence](../research/RadixEraseCosts.v). The [checks on the generated rules](../../../inet/combined/README.md) are separate. The following asymptotic result concerns the original checker.

## Cost of the checker

- The serial front end checks record boundaries and scope and indexes raw and erased terms by their original addresses. A bottom-up pass assigns exact names to subtrees. In a tree certificate, the total weight of the remaining rank, target and conversion-path visits is at most nine times the size of the framed syntax. Each visit costs $O(w)$ interactions for $w$-bit addresses. [Ordinary index](../research/RadixOrdinaryRawBackend.v) · [Tree work](../research/RadixRAMTreeCosts.v)
- Each dyadic naming level calls a fixed number of sorts, scans and joins on \(O(q+1)\) records. Its original windows and seam-crossing blocks need only the preceding level's names. Keys such as a pair of names or a view number and an offset are sorted as tuples. Aligned offsets use shifts by known powers of two. The per-level arithmetic consists of additions, subtractions, shifts and comparisons, each costing \(O(\ell)\) per record. The occurrence lists, pieces and markers also occupy \(O(q+1)\) records. [Occurrence views](../research/RadixOccurrenceGroups.v) · [Catalog size bound](../research/RadixCatalog.v)
- Completed tables stay attached by their roots while the next level runs. A complete archive can contain \(O((q+1)\ell)\) rows. Arbitrary-level reads of interval keys, closedness or ordinary path endpoints occur in a fixed number of query batches. Each batch computes its requested levels locally from lengths and joins against the archive once. Copying, scanning or discarding a whole archive on these occasions costs \(O((q+1)\ell^2)\). The per-level loops above leave the inactive archives in place. [Physical interval queries](../PRAMRangePort.v) · [Marked steps](../PRAMStepCells.v)
- A compact application borrows the domain of the cited declaration. Exact subtree names handle written, lifted and synthesized-product comparisons with a closed domain. A rank test is charged to the argument proof's rank weight. A nested application emits two operand addresses, the exact erasure class and the argument's closedness bit. All the ordinary and shared requests together cost $O((q+1)(w+1))$ interactions, including the lookups needed to issue those rows. [Shared applications](../research/RadixCompactSharedJob.v) · [Complete queue](../research/RadixCompactIssued.v)

There are \(O(\ell)\) dependent batches on \(O(q+1)\) records and a constant number on \(O((q+1)\ell)\) records. The serial reader costs \(O(n+1)\), including rejection of an impossible length. The resulting total is \(O(n+1+(q+1)\ell^2)=O((n+1)\log(n+2))\). The naming sorts take \(O(\ell^4)\) rounds. The parser and the typing queue can perform their bounded word traversals sequentially in \(O(n+1)\) rounds. The finite control loops over levels and key bits. It forks the traversal of each record tree inside the interaction net. [Serial reader](../NetBits.v)

The [checked sharpness family](../research/RadixSharp.v) exports \(r\geq1\) copies of the identity on the universe, followed by two nested uses of the first export. All streams are accepted, have exactly \(q=32r+24\) words, and contribute \(2r\) operand tokens to the shared catalog. Each of \(\Theta(\ell)\) levels performs \(\Theta(\ell)\) passes on at least \(2r\) real rows. Their leaf visits alone cost \(\Omega(n\log n)\). Thus one is the smallest logarithmic work exponent for this schedule. The best possible work over all correct interaction nets remains open.

The serial decision starts the one-head reader on the raw bits. Its compact branch assigns body and domain slots to requests at their application and declaration sites. It records marker presence per shared body and computes closure flags alongside erasure. The scope pass establishes closure of the shared targets. It sorts pairs at the encoded width using private bit cursors on the pruned tree. It compares adjacent fields directly, so execution never expands a padded pair into a unary Rocq number. The table and the verdict agree with their specifications, including when identical operands occupy different slots. [Serial decision](../research/RadixSerial.v) · [Slot assignment](../research/RadixAddressed.v) · [Padded ranking](../research/RadixFixedLevel.v)

Each parent assigns a distinct return slot to each child request. Sorting the replies by that slot recovers the two names in parent order, including repeated requests and missing entries. For the connected physical lookup, Rocq follows the sort, transposition and scan to the actual answer bits. With $q$ serialized words there are at most $21(q+1)$ packets. Each packet has at most $(b+23)\ell$ bits, accounting for the address, the tag, and either the return position or the stored value. The sum of the measured work over these lookups, all pair sorts, and the archive sort is $O((n+1)\log(n+2))$ for the same parsed file. [Level tables](../research/RadixLevelGather.v) · [Physical lookup and its widths](../research/RadixPaddedGather.v)

[The end-to-end theorem](../research/RadixPhysicalVerification.v) chooses a fixed finite interaction net for each format and characterizes its Boolean by the original encoded judgment or checked theorem file. The [tree trace](../research/RadixRAMTreeVerdict.v) uses linear rounds and work. The [compact trace](../research/RadixCompactSerialVerdict.v) runs on arbitrary serial input, including malformed streams. The [prefix](../research/RadixCompactEvents.v) builds the naming program, the directories and the queue from the same words. The [queue](../research/RadixCompactIssued.v) pairs its emitted jobs with a permutation of all typing requests, preserving multiplicity. [Retirement](../research/RadixCompactRetire.v) erases the working tables, using the size witnesses from the original execution. The [saved program](../research/RadixCompactVerdict.v) compares the selected views and produces the sole verdict. Its end-to-end bounds are $O(n+1)$ rounds and $O((n+1)\log(n+2))$ interactions.

The [verification receipt](receipt.json) gives the kernel result, assumption comparison and checks of both paper editions and the exposition. Its [source manifest](sources.sha256) covers all 1,111 ExplicitPTS sources. The full audit used the kernel at `c8d597b45`. This branch retains the kernel from `explicit` at `c6db8ca0b`.
