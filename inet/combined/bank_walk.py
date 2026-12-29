"""Build ordered word banks and pass record positions through open branches."""

from typing import NamedTuple

from combine import emitter
from dispatch import GROUPS, TRIPLES
from verify import check_table


class Bank(NamedTuple):
    mark: int
    states: tuple
    replies: tuple
    entries: tuple
    digits: tuple


# Each digit alphabet has two four-position record cycles. The first entry
# starts the first cycle and the other two start the second.
WORDS = Bank(59, (398, 221, 451, 231, 201, 254, 370, 278),
             (18, 19, 20, 21, 22, 23, 24, 25),
             ((38, 500), (68, 418), (68, 500)), (59, 60, 527))
RAW = Bank(60, (517, 518, 275, 276, 267, 271, 272, 269),
           (19, 20, 17, 18, 23, 24, 21, 22),
           ((68, 239), (38, 243), (38, 246)), (92, 93, 534))
BANKS = (WORDS, RAW)
FORK, BLANK = 16, 56
PASS_THROUGH = (0, 2, 4, 5)
NEXT = (1, 2, 3, 0, 5, 6, 7, 4)
DEPTH = 2

# The open graph tests also use these private labels before sharing.
TOKENS = range(664, 672)
WALK = 675
ENDS = (678, 682)


def _rows(table):
    return {tuple(row["pair"]): row for row in table["rules"]}


def _origins(classified, pre):
    """Check that the affected padding and conversion pairs are unambiguous."""
    origins = {
        (94, 403): (97, 590),
        (16, 282): (19, 376), (60, 282): (63, 376),
        (2, 476): (2, 694), (19, 476): (22, 694), (68, 476): (71, 694),
        (16, 381): (19, 875), (60, 381): (63, 875), (39, 389): (42, 576),
    }
    for pair, origin in origins.items():
        assert [(a, b) for a, b in classified if (pre[a], pre[b]) == pair] == [origin]


def _retired(union, classified, classes, pre):
    """Follow all three source walkers and remove only their exclusive pairs."""
    rows = _rows(union)
    names = [pre[i] for i in classes]
    dead, callers = set(), set()
    for fork, mark, join, bank in ((582, 584, 3599, WORDS), (1103, 1102, 5331, WORDS),
                                   (1435, 1434, 6033, RAW)):
        states = {y for (x, y), r in rows.items() if x == fork and r["agents"] == [y, join]}
        assert len(states) == 8 and {names[y] for y in states} == set(bank.states)
        local = states | {join}
        entries = {(x, y) for (x, y), r in rows.items()
                   if y not in local and states.intersection(r["agents"])}
        assert len(entries) == 3 and {(names[x], names[y]) for x, y in entries} == set(bank.entries)
        callers.update(entries)

        frame, = {r["agents"][1] for (_, y), r in rows.items() if y == join}
        assert all(y in local or {frame, join}.isdisjoint(r["agents"])
                   for (_, y), r in rows.items())
        dead.update(local | {frame})
        for y in states:
            if bank.states.index(names[y]) in PASS_THROUGH:
                scan, = rows[mark, y]["agents"]
                assert [p for p, r in rows.items() if scan in r["agents"]] == [(mark, y)]
                dead.add(scan)
    changed = set(WORDS.entries + RAW.entries)
    assert {(x, y) for x, y in rows if (names[x], names[y]) in changed} == callers

    # A live source cancels a deletion at either grouping. A classified
    # control also keeps its own dispatch. Include the two zero triples
    # specialized from the raw digits between the grouping steps.
    gone = {(classes[x], classes[y]) for x, y in rows if y in dead}
    gone -= {(classes[x], classes[y]) for x, y in rows if y not in dead}
    wrapped = {y for group in GROUPS for y in group}
    gone = {(x, y) for x, y in gone if y not in wrapped}
    gone |= {(t, y) for x, y in gone for t in (919, 926) if TRIPLES[t] == x}
    retired = {(pre[x], pre[y]) for x, y in classified if (x, y) in gone}
    retired -= {(pre[x], pre[y]) for x, y in classified if (x, y) not in gone}
    assert len(retired) == 67
    return retired


def _entry(row, state, token, end):
    """Replace the initiating state, retaining its input and result wires."""
    agents = row["agents"].copy()
    assert agents[0] == state
    agents[0] = WALK
    first = len(agents)
    agents.extend([token, end])
    move = {(0, 1): [first, 1], (0, 2): [first + 1, 2]}
    wires = [[move.get(tuple(port), port) for port in edge] for edge in row["wires"]]
    wires.extend([[[0, 1], [first, 0]], [[0, 2], [first + 1, 0]], [[0, 3], [first + 1, 1]]])
    return dict(row, agents=agents, wires=wires)


def _traverse(rows, emit, fresh):
    """Right-to-left walk with separate state, accumulator and tree wires."""
    tokens = [fresh(1, True) for _ in TOKENS]
    assert tokens == list(TOKENS)
    walk, latch = fresh(3), fresh(3)
    # A walk has three ports for the incoming token, outgoing token and
    # rebuilt tree. Both children may start descending before a token arrives.
    emit(FORK, walk, 1, (walk, 2, -1, -2), 0, (walk, -1, 3, -3), 4, (FORK, -3, -2))
    for tick in tokens:
        emit(tick, latch, 1, (tick, 0), 2, 3)
    descent = [walk]
    for _ in range(DEPTH):
        # At the top levels withhold the left child until the token returns
        # from the right. The accumulator carried by that token can be open.
        child = descent[-1]
        descent.append(fresh(3))
        release = (latch, -1, 0, (child, -1, 3, -3))
        emit(FORK, descent[-1], 1, (child, 2, release, -2), 4, (FORK, -3, -2))
    assert descent[-1] == WALK

    for bank, expected in zip(BANKS, ENDS, strict=True):
        look, leaf, end, strip = fresh(3), fresh(3), fresh(2), fresh(2)
        assert end == expected
        # Only the empty bank contains a blank. Inspect just the root leaf.
        mark = bank.mark
        for child in descent[:-1]:
            emit(mark, child, 1, (leaf, 0, 2, 3))
        emit(mark, WALK, 0, (look, 1, 2, 3))
        emit(BLANK, look, 0, 1, 2, (mark, (BLANK,)))
        for digit in bank.digits:
            emit(digit, look, 1, (leaf, (digit, 0), 2, 3))

        for j, tick in enumerate(tokens):
            emit(tick, end, 2, (bank.replies[j], 1, 0))
            k = NEXT[j]
            if j in PASS_THROUGH:
                emit(tick, leaf, 2, (tokens[k], 0), 3, (mark, 1))
            else:
                scan, = rows[mark, bank.states[j]]["agents"]
                # The next position is known. Its accumulator wire -1 will
                # be filled by the scan when the corresponding reply arrives.
                emit(tick, leaf, 1, (scan, 0, (strip, 3, -1)), 2, (tokens[k], -1))
                emit(bank.replies[k], strip, 0, 2, 1, 3)
        for key, j in zip(bank.entries, (0, 4, 4), strict=True):
            rows[key] = _entry(rows[key], bank.states[j], tokens[j], end)


def _unwrapped(row, digit, go):
    """Send an existing digit result straight through the reply's single port."""
    agents = row["agents"].copy()
    assert agents.count(39) == 1
    reply = agents.index(39)
    assert [[-1, 1], [reply, 0]] in row["wires"]

    def remap(port):
        i, p = port
        if i == reply:
            assert p == 1
            return [-1, 1]
        return [i - 1, p] if i > reply else port

    wires = [[remap(a), remap(b)] for a, b in row["wires"] if [reply, 0] not in (a, b)]
    del agents[reply]
    return dict(pair=[digit, go], agents=agents, wires=wires)


def _convert(rows, emit, fresh):
    """Expose the translated constructor while filling its child wires."""
    convert, reply, join = 381, 39, 389
    go = fresh(1)
    del rows[FORK, convert], rows[RAW.mark, convert]
    emit(RAW.mark, go, 0, (go, -1), 1, (WORDS.mark, -1))
    emit(BLANK, go, 0, (BLANK,))
    # Every real leaf has a first digit. The existing scan handles its tail.
    for digit in RAW.digits:
        rows[digit, go] = _unwrapped(rows[digit, convert], digit, go)
    emit(FORK, go, 0, (go, -1), 1, (go, -2), 2, (FORK, -1, -2))

    # Below the scheduled levels, only the right edge sends a completion
    # signal. At each scheduled fork this signal releases the next sibling.
    last = fresh(1)
    emit(FORK, last, 0, (go, -1), 1, (last, (join, -1, 2)))
    emit(RAW.mark, last, 0, (go, -1), 1, (reply, (WORDS.mark, -1)))
    for level in range(DEPTH):
        current = convert if level == DEPTH - 1 else fresh(1)
        resume = fresh(2)
        emit(FORK, current, 0, (last, (resume, 1, 2)))
        emit(reply, resume, 1, (last, (join, 0, 2)))
        emit(RAW.mark, current, 0, (go, -1), 1, (reply, (WORDS.mark, -1)))
        last = current


def optimize(table, union, classified, classes, pre):
    """Install both open traversals before sharing private symbols."""
    tags = table["symbols"].copy()
    rows = _rows(table)
    origins = _rows(classified)
    _origins(origins, pre)
    retired = _retired(union, origins, classes, pre)
    emit = emitter(tags, rows)

    def fresh(arity, positive=False):
        tags.append(dict(positive=positive, arity=arity))
        return len(tags) - 1

    # Carry an unmatched last tree into the next level. Preserve the blank
    # root for an empty bank, which has a separate entry rule.
    del rows[94, 403]
    emit(94, 403, (FORK, 0, 1), (443, (94,), 2))
    for pair in ((16, 282), (60, 282), (2, 476), (19, 476), (68, 476)):
        del rows[pair]
    _traverse(rows, emit, fresh)
    for pair in retired:
        del rows[pair]
    assert (len(tags), len(rows)) == (684, 9932)
    _convert(rows, emit, fresh)
    assert (len(tags), len(rows)) == (689, 9944)
    result = dict(table, symbols=tags, rules=[rows[p] for p in sorted(rows)], rule_count=len(rows))
    check_table(result)
    print("Word banks checked 9 walk entries and", len(retired), "exclusive walker pairs")
    return result
