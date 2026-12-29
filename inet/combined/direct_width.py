"""Close short words only after the record-count and dispatch tests.

The input to this pass is the shared traversal table, before final numbering.
Names refer to the roles on this reader path. Check the two modified pairs
against the complete classifier before sharing.
"""

from combine import emitter

ZERO, END = 93, 94
ZERO_BLOCK = 578
MIDDLE, LOW, PAIRS, CONTINUE = 421, 164, 163, 171
CHAIN, FULL, ODD, FINISH = 211, 516, 558, 597
BANK, DIRECT, LIBRARY = 23, 58, 38


def check_reader_origins(classified, classes):
    targets = {(ODD, CHAIN): (998, 978), (535, MIDDLE): (927, 987)}
    for pair, expected in targets.items():
        origins = [(x, y) for x, y in (r["pair"] for r in classified["rules"])
                   if (classes[x], classes[y]) == pair]
        assert origins == [expected], (pair, origins)
    print("Both reader entries have unique preimages")


def guard_width(table):
    tags = table["symbols"].copy()
    rows = {tuple(r["pair"]): r for r in table["rules"]}
    emit = emitter(tags, rows, replace=True)

    def fresh(arity, positive=False):
        tags.append(dict(positive=positive, arity=arity))
        return len(tags) - 1

    # An odd half-width e has one pair straddling its middle. For 00
    # the top bit of the low half and the first high bit are both zero.
    # Require four further low pairs (a triple mark and at least one
    # more mark). Then e >= 9 and even e-2 leaves all six tag bits.
    middle, probe, inspect = (fresh(4) for _ in range(3))
    pending = fresh(2)
    emit(535, MIDDLE, 1, (middle, 0, 2, 3, 4))
    # Restore a short counter and take the ordinary low-half transition.
    for mark, saved, offset in [(ZERO, (ZERO, 0), 1), (END, (END,), 0)]:
        emit(mark, middle, saved,
             (LOW, offset, (END,), (56,), (ZERO, -1), offset + 1,
              (CHAIN, -1, offset + 2), offset + 3))
    emit(ZERO_BLOCK, middle, 0, (probe, 1, 2, 3, 4))
    emit(END, probe, 0, (PAIRS, (END,), (END,), (56,), (ZERO, -1), 1,
                         (CHAIN, -1, 2), 3))
    for mark in (ZERO, ZERO_BLOCK):
        emit(mark, probe, 1, (inspect, (mark, 0), 2, 3, 4))

    # The next pair (i,j) would give the suffix i,j,0. A pending
    # cell holds an open wire after i and owes exactly two zero bits.
    for i in range(2):
        for j in range(2):
            suffix = (ZERO - i, (92, (ZERO, -1))) if j else (ZERO - i, -1)
            cell = CHAIN if j else pending
            emit(535 + 2*i + j, inspect, 0,
                 (CONTINUE, 1, (END,), (56,), suffix, 2, (cell, -1, 3), 4))
    emit(FULL, pending, (FULL, 0, 1, 2), (CHAIN, -1, 4), (ZERO, (ZERO, -1)), 3)

    # Reverse a prefix of pending cells. On encountering an ordinary
    # cell, pay for the two omitted bits throughout the reversed prefix
    # and on the rest of the original queue, independently.
    reverse, restore, pad = (fresh(n, True) for n in (3, 2, 0))
    done, decide = fresh(0), fresh(2)
    close = fresh(0, True)
    zeros = (ZERO, (ZERO, (END,)))
    emit(ODD, pending, 3, (reverse, 0, 1, (pending, 2, (done,))))
    emit(ODD, CHAIN, 3, (restore, 0, 1), (END,), 2)
    emit(reverse, pending, 4, (reverse, 0, 1, (pending, 3, 2)))
    emit(reverse, CHAIN, 4, (restore, 0, 1), (END,), 3, (pad,), 2)
    emit(restore, pending, 3, (restore, 0, 1), zeros, 2)
    emit(restore, CHAIN, 3, (restore, 0, 1), (END,), 2)
    emit(restore, FINISH, 2, (BANK, 0, 1))

    # An all-pending bank exposes both tags before the tails close.
    # The prefix switch replies through decide. Only DIRECT can use
    # record positions as addresses, since its rows have four words.
    emit(reverse, FINISH, 3, (BANK, 0, (decide, 2, 1)))
    emit(DIRECT, decide, (DIRECT, *range(6)), 7, 6, (close,))
    emit(LIBRARY, decide, (LIBRARY, 0), 2, 1, (pad,))
    for action, suffix in [(pad, zeros), (close, (END,))]:
        emit(action, pending, 1, (action,), suffix, 0)
        rows[action, done] = dict(pair=[action, done], agents=[], wires=[])

    return dict(table, symbols=tags, rules=[rows[key] for key in sorted(rows)],
                rule_count=len(rows))



def check_guard(table, guarded):
    """Test counter probes, mixed queues and both replies with fixed open ports."""
    from itertools import product
    from check_pipeline import net, reducer
    from replay import canonical, expand

    reference, reduce = map(reducer, (table, guarded))
    tags = guarded["symbols"]
    arity = [s["arity"] for s in tags]
    pending, done, decide = (len(table["symbols"]) + i for i in (3, 7, 8))
    end = (END,)
    zeros = (ZERO, (ZERO, end))

    def expected(*equations):
        rows = {}
        emitter(tags, rows)(ZERO, LOW, *equations)
        row = rows[ZERO, LOW]
        return canonical(expand(row["agents"], row["wires"], {}), arity)

    # A short counter must leave the entire continuation intact.
    for count in (end, (ZERO, 1), (ZERO_BLOCK, end)):
        graph = net(((535, 0), (MIDDLE, count, 2, 3, 4)))
        assert reference(graph) == reduce(graph), count

    for mark, i, j in product((ZERO, ZERO_BLOCK), range(2), range(2)):
        count = (mark, 1)
        pair = (535 + 2*i + j, 0)
        graph = net(((535, pair), (MIDDLE, (ZERO_BLOCK, count), 2, 3, 4)))
        suffix = (ZERO - i, (ZERO - j, (ZERO, -1))) if j else (ZERO - i, -1)
        cell = CHAIN if j else pending
        assert reduce(graph) == expected(
            0, (CONTINUE, count, end, (56,), suffix, 2, (cell, -1, 3), 4))

    # On a high one, exposing a pending tail to the full-width
    # continuation must insert its two zeros before the ordinary tail.
    original = net(((FULL, 0, 1, 2), (CHAIN, 3, 4)))
    nodes, edges = original
    edges.remove(((1, 1), (-1, 3)))
    nodes.update({2: ZERO, 3: ZERO})
    edges.extend([((1, 1), (2, 1)), ((2, 0), (3, 1)), ((3, 0), (-1, 3))])
    assert reference(original) == reduce(net(((FULL, 0, 1, 2), (pending, 3, 4))))

    for n in range(1, 5):
        for cells in product((CHAIN, pending), repeat=n):
            queue = (FINISH, 2)
            tails = []
            for k, cell in reversed(list(enumerate(cells, 3))):
                queue = (cell, k, queue)
                tails.extend((k, end if cell == CHAIN else zeros))
            actual = reduce(net(((ODD, 0, 1), queue)))
            if CHAIN in cells:
                assert actual == expected(2, (BANK, 0, 1), *tails), cells
            else:
                saved = (done,)
                for k in range(3, 3+n):
                    saved = (pending, k, saved)
                assert actual == expected(2, (BANK, 0, (decide, saved, 1)))

        for reply, tail in [(DIRECT, end), (LIBRARY, zeros)]:
            answer = (reply, *range(n+1, n+1+arity[reply]))
            saved = (done,)
            tails = []
            for k in range(1, n+1):
                saved = (pending, k, saved)
                tails.extend((k, tail))
            assert reduce(net((answer, (decide, saved, 0)))) == expected(0, answer, *tails)
    print("Checked 11 counter probes, full-width recovery, 30 ending queues and 8 dispatch replies")
