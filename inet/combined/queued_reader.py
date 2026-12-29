"""Advance the width counter while a chain of readers consumes the serial input.

Labels are local to the coded table, before sharing private symbols. A reader
has three auxiliary wires for the saved prefix, unread suffix and new prefix.
The next reader can be installed before the preceding one has seen any bits.
"""

from itertools import product

from check_pipeline import net, reducer, word
from combine import emitter
from replay import canonical, expand


ZERO, END = 93, 94
PAIR = 535
BOUNDARY, SECOND, GROW, MARKS = 539, 187, 163, 479
SPLIT, FINISH = 474, 576


def _retire(rows, pre, classified, chunks):
    """Check all classified preimages of the replaced and deleted pairs."""
    # The seven chunks, width growth, legal end and truncated first pair.
    origins = {(chunk, MARKS): (942 + i, 934) for i, chunk in enumerate(chunks)}
    origins.update({(ZERO, GROW): (96, 933), (END, GROW): (97, 933),
                    (END, BOUNDARY): (97, 931), (END, SECOND): (97, 940)})
    # Reader continuations, two final counters and second-digit readers.
    removed = {935, 936, 937, 938, 939, *range(950, 972)}
    retired, kept = set(), set()
    for row in classified["rules"]:
        x, y = row["pair"]
        pair = pre[x], pre[y]
        if pair in origins:
            assert origins[pair] == (x, y)
        (retired if y in removed else kept).add(pair)
    assert len(origins) == 11 and origins.keys() <= kept
    assert len(retired) == 78 and retired.isdisjoint(kept)
    for pair in retired:
        del rows[pair]


def stream_pairs(table, pre, classified):
    tags = table["symbols"].copy()
    rows = {tuple(r["pair"]): r for r in table["rules"]}
    chunks = pre[942:949]
    _retire(rows, pre, classified, chunks)
    emit = emitter(tags, rows, replace=True)

    def label(arity, positive=False):
        tags.append(dict(positive=positive, arity=arity))
        return len(tags) - 1

    # Each reader has one initial state and one state per first digit.
    one = [label(3) for _ in range(3)]
    erase = label(0)
    two = [label(3) for _ in range(3)]
    failed = label(0, True)

    for i in range(2):
        for states in (one, two):
            emit(ZERO - i, states[0], 0, (states[i + 1], 1, 2, 3))
        for j in range(2):
            saved = (PAIR + 2*i + j, 1)
            emit(ZERO - j, one[i + 1], 0, 2, saved, 3)
            emit(ZERO - j, two[i + 1], 0, (one[0], saved, 2, 3))

    # A missing digit must never look like a legal end at the next boundary.
    # Preserve complete pairs and use the ordinary truncated-pair cleanup.
    for states in (one, two):
        for state in states:
            emit(END, state, (failed,), 1, 0, 2)
        emit(failed, states[0], (failed,), 1, 0, 2)
    rows[failed, BOUNDARY] = dict(rows[END, SECOND], pair=[failed, BOUNDARY])

    for n, chunk in enumerate(chunks, 1):
        # Build the chain backwards, using a single leading reader for odd n.
        # Wire -k carries the updated prefix of reader k to the next reader.
        count = (n + 1) // 2
        suffix = -(count + 1)
        chain = suffix
        for k in range(count, 0, -1):
            start = one[0] if k == 1 and n % 2 else two[0]
            chain = (start, 2 if k == 1 else 1 - k, chain, -k)
        emit(chunk, MARKS, 1, chain, 0, (MARKS, suffix, -count, 3, 4, (chunk, 5), 6))

    # Width growth adds one pair for each word already counted.
    emit(ZERO, GROW, 0, (GROW, -1, -2, 3, (ZERO, 4), (ZERO, 5), 6, 7),
         1, (one[0], 2, -1, -2))
    emit(END, GROW, 2, (MARKS, 0, 1, (ZERO, 4), 3, 5, 6))

    # At a legal end neither counter is needed by the splitter.
    emit(END, BOUNDARY, 3, (FINISH, (SPLIT, 0, (END,), 4)), 2, (erase,), 1, (erase,))
    emit(ZERO, erase, 0, (erase,))
    rows[END, erase] = dict(pair=[END, erase], agents=[], wires=[])

    result = dict(table, symbols=tags, rules=[rows[p] for p in sorted(rows)],
                  rule_count=len(rows))
    _check_readers(table, result, one[0], two[0], failed, chunks)
    return result


def _check_readers(before, after, single, double, failed, chunks):
    reference, reduce = map(reducer, (before, after))
    tags = after["symbols"]
    arity = [tag["arity"] for tag in tags]

    def expected(bits, width):
        # Open port 0 is the prefix already saved. Consumed pairs accumulate
        # in reverse order. A truncated pair contributes no constructor.
        saved = 0
        for i in range(0, min(width, len(bits)) - 1, 2):
            saved = (PAIR + 2*bits[i] + bits[i + 1], saved)
        suffix = word(bits[width:], ZERO) if len(bits) >= width else (failed,)
        rows = {}
        emitter(tags, rows)(END, single, 1, suffix, 2, saved)
        row = rows[END, single]
        return canonical(expand(row["agents"], row["wires"], {}), arity)

    reads = 0
    for n in range(8):
        for bits in product(range(2), repeat=n):
            for reader, width in ((single, 2), (double, 4)):
                graph = net((word(bits, ZERO), (reader, 0, 1, 2)))
                assert reduce(graph) == expected(bits, width), (bits, reader)
                reads += 1

    # Compare complete counter reactions with the original reader at every
    # truncation point. Close the discarded counters for the rejection path.
    def compare(left, right):
        graph = net((left, right))
        assert reference(graph) == reduce(graph), (left, right)

    end = (END,)
    counters = 0
    for n in range(len(chunks) + 1):
        for size in range(2*n + 2):
            stream = word(([0, 1]*n + [1])[:size], ZERO)
            saved, rest, count = (end, end, end) if size < 2*n else (0, 1, 2)
            compare(word([0]*n, ZERO), (GROW, stream, saved, rest, count, end, end, 3))
            counters += 1
            if n:
                compare((chunks[n - 1], rest), (MARKS, stream, 0, 2, 3, 4, 5))
                counters += 1
    for i, j in product(range(4), repeat=2):
        compare(end, (BOUNDARY, 0, word([0]*i, ZERO), word([0]*j, ZERO), 1, 2))
        counters += 1
    assert (reads, counters) == (510, 158)
    print("Checked", reads, "open pair reads and", counters, "counter reactions")
