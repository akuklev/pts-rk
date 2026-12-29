"""Specialize the grouped-word reader, radix replies and digit traversals.

The numeric IDs in this module refer to the checked 760-symbol grouping.
All new controls are private until the last compatibility search.
"""

from combine import emitter
from check_width import check_width

ONE, ZERO, END, CELL = 95, 96, 97, 19


def optimize(table, keep):
    tags = table["symbols"].copy()
    rules = {tuple(r["pair"]): r for r in table["rules"] if tuple(r["pair"]) in keep}
    assert set(rules) == keep

    def label(arity, positive=False):
        tags.append(dict(positive=positive, arity=arity))
        return len(tags) - 1

    assert table["input"]["digits"] == [ZERO, ONE] and table["input"]["end"] == END
    reader(rules, tags, label)
    gauge(rules, label)
    replies(rules, label)
    original = rules.copy()
    copies = [(state, ZERO) for state in (232, 266, 410, 664, 566, 173, 297, 301)]
    identities = [(664, 63), (565, ZERO)]
    for control, _ in copies:
        stream_copy(rules, tags, label, control)
    for control, zero in identities:
        identity(rules, control, zero)
    check_width(tags, rules, original, copies + identities)
    return dict(table, symbols=tags, rules=[rules[k] for k in sorted(rules)], rule_count=len(rules))


def reader(rules, tags, label):
    """Build full and short banks while consuming the reversed bit stream."""
    empty = (END,)
    erase, done, dispatch = 231, 158, 407
    emit = emitter(tags, rules)
    # Divide the unary width counter by two, then reuse it for both halves.
    split, odd = label(3), label(3)
    start = [label(4) for _ in range(2)]
    high = {(wide, parity): label(6) for wide in range(2) for parity in range(2)}
    read_high = {key: label(6) for key in high}
    low = [label(7) for _ in range(2)]
    read_low = [label(7) for _ in range(2)]
    drop = [label(3) for _ in range(2)]
    resume = label(2)
    assert rules[END, 676]["agents"] == [582, END]
    del rules[END, 676]
    emit(END, 676, 1, (split, 0, empty, 2))
    emit(ZERO, split, 0, (odd, 1, 2, 3))
    emit(ZERO, odd, 0, (split, 1, (ZERO, 2), 3))
    emit(END, split, 0, (start[0], 1, empty, empty, 2))

    # wide becomes sticky as soon as any high bit is set. The high phase
    # tracks the parity of the half-width for the short bank's leading pad.
    for wide in range(2):
        emit(END, start[wide], 0, (drop[wide], 1, 2, 3))
        for bit in (ONE, ZERO):
            emit(bit, start[wide], 1, (high[wide, 0], (bit, 0), empty, empty, 2, 3, 4))
        for parity in range(2):
            h, read = high[wide, parity], read_high[wide, parity]
            emit(ZERO, h, 1, (read, 0, (ZERO, 2), 3, 4, 5, 6))
            for bit in (ONE, ZERO):
                after = high[1 if bit == ONE else wide, 1 - parity]
                emit(bit, read, 1, (after, 0, 2, (bit, 3), 4, 5, 6))
            pad = empty if parity else (ZERO, empty)
            emit(END, h, 1, (low[wide], 0, empty, pad, 2, 3, 4, 5))

        # In the low phase prepend the same bit to each word, then put
        # both completed words on their respective banks.
        emit(ZERO, low[wide], 1, (read_low[wide], 0, (ZERO, 2), 3, 4, 5, 6, 7))
        for bit in (ONE, ZERO):
            emit(bit, read_low[wide], 1, (low[wide], 0, 2, (bit, 3), (bit, 4), 5, 6, 7))
        emit(END, low[wide], 0, (start[wide], 1, (CELL, 2, 4), (CELL, 3, 5), 6))
        emit(ZERO, drop[wide], 0, (drop[wide], 1, 2, 3))

    # The first bank is short and the second full. Wait for the unused
    # bank's eraser before handing the retained bank to the prefix switch.
    emit(END, drop[1], 0, (erase, (resume, 1, 2)))
    emit(END, drop[0], 1, (erase, (resume, 0, 2)))
    emit(done, resume, 0, (dispatch, 1))


def gauge(rules, label):
    """Turn word parity into workspace sizes during the return traversal."""
    # The counter skips three bits, then alternates between two states.
    # An odd word ends in 547. A private result makes every return tick,
    # including non-wrapping frames 304 and 305. The first restore frame
    # puts the ordinary result back, so no mode flag escapes this walk.
    short = label(4, positive=True)
    row = rules[END, 547]
    assert row["agents"][0] == 60
    rules[END, 547] = dict(row, agents=[short] + row["agents"][1:])
    for frame in range(302, 308):
        restore = frame >= 306
        source = frame if restore else 302 + frame % 2
        row = rules[60, source]
        assert row["agents"][0] == 60
        agents = [60 if restore else short] + row["agents"][1:]
        rules[short, frame] = dict(row, pair=[short, frame], agents=agents)


def replies(rules, label):
    """Deliver the previous radix reply and gather the next request in one walk."""
    op = (71, 63)
    gather = (567, 265, 266)  # two requests and a final cleanup
    deliver = (232, 410)
    modes = (232, 662, 554, 410, 664)
    descend = [label(2) for _ in op]
    peek = [label(2) for _ in op]
    fused = {(down, up): label(1) for down in modes for up in gather}

    def put(x, y, agents, wires):
        rules[x, y] = dict(pair=[x, y], agents=agents, wires=wires)

    # Only this entry unambiguously starts the reply protocol. Private
    # controls keep the new traversal separate from all other uses.
    assert rules[63, 404]["agents"] == [265, 571]
    put(63, 404, [265, descend[1]], rules[63, 404]["wires"])
    for i, down in enumerate(deliver):
        for x in (71, 41, 42):
            put(x, descend[i], [peek[i]], rules[x, 272]["wires"])
        for j, x in enumerate(op):
            put(x, peek[i], [fused[down, gather[j]], descend[j]], rules[x, 404]["wires"])
        put(64, peek[i], [fused[down, gather[2]]], rules[64, 404]["wires"])

    for (down, up), control in fused.items():
        # Both traversals split the same way at a fork. Keep the gather join.
        for fork in (24, 21, 20):
            split = rules[fork, down]
            left, join, right = split["agents"]
            assert left == down and join == 271
            assert split["wires"] == rules[fork, up]["wires"]
            agents = [fused[left, up], rules[fork, up]["agents"][1], fused[right, up]]
            put(fork, control, agents, split["wires"])
        # At a leaf the delivery may prepend a digit. Attach it to the
        # second boundary of the gather rule for the updated leaf.
        for leaf in (18, 22, 23, 25):
            row = rules[leaf, down]
            live, updated, *digit = row["agents"]
            assert live == 71 and digit in ([], [58], [56])
            assert row["wires"] == rules[25, 410 if digit else 232]["wires"]
            after = rules[updated, up]
            agents = after["agents"] + digit
            wires = after["wires"]
            if digit:
                i = len(agents) - 1
                wires = [[[i, 0] if port == [-1, 1] else port for port in edge] for edge in wires]
                wires.append([[i, 1], [-1, 1]])
            put(leaf, control, agents, wires)


def outputs(rules, control, bit, tag, count):
    """Read the letter map of a traversal from its descent and return rules."""
    down = rules[bit, control]
    head, frame = down["agents"]
    assert head == control
    assert down["wires"] == [[[1, 1], [-1, 1]], [[0, 1], [1, 0]], [[-1, 0], [0, 0]]]
    up = rules[tag, frame]
    result, *digits = up["agents"]
    assert result == tag and len(digits) == count
    expected = []
    for j in range(count):
        expected.extend([[[j + 1, 1], [-1, j]], [[0, j + 1], [j + 1, 0]]])
    assert up["wires"] == expected + [[[0, 0], [-1, count]]]
    return digits


def identity(rules, control, zero):
    """Hand back an unchanged word without walking its tail."""
    end = rules[zero + 1, control]
    tag, terminator = end["agents"]
    assert terminator == zero + 1
    assert end["wires"] == [[[0, 1], [1, 0]], [[0, 0], [-1, 0]]]
    for bit in (zero, zero - 1):
        assert outputs(rules, control, bit, tag, 1) == [bit]
        wires = [[[-1, 0], [1, 1]], [[1, 0], [0, 1]], [[0, 0], [-1, 1]]]
        rules[bit, control] = dict(pair=[bit, control], agents=[tag, bit], wires=wires)


def stream_copy(rules, tags, label, control, zero=ZERO):
    """Build one or two output chains during descent, with no return stack."""
    end = rules[zero + 1, control]
    tag = end["agents"][0]
    count = tags[tag]["arity"]
    assert count in (1, 2)
    # Private state ports are heads, open tails, then the return wire.
    last = 2 * count + 1
    state = label(last)
    for bit in (zero, zero - 1):
        agents = [state] + outputs(rules, control, bit, tag, count)
        step = [[[-1, 0], [0, 0]]]
        step += [[[j + 1, 1], [0, 1 + j + count]] for j in range(count)]
        # First digit supplies the heads. Subsequent digits fill the old
        # tails, forwarding the heads and return wire unchanged.
        first = step + [[[-1, 1], [0, last]]]
        first += [[[j + 1, 0], [0, 1 + j]] for j in range(count)]
        more = step + [[[-1, last], [0, last]]]
        more += [[[j + 1, 0], [-1, count + 1 + j]] for j in range(count)]
        more += [[[-1, j + 1], [0, j + 1]] for j in range(count)]
        rules[bit, control] = dict(pair=[bit, control], agents=agents, wires=first)
        rules[bit, state] = dict(pair=[bit, state], agents=agents, wires=more)

    # Attach the original suffixes, including any padding, to the open
    # tails and connect the saved heads to the result constructor.
    def attach(slot):
        i, j = slot
        if i < 0:
            return [-1, last - 1]
        if i == 0 and j:
            return [-1, count + j - 1]
        return slot

    wires = [[attach(a), attach(b)] for a, b in end["wires"]]
    wires += [[[-1, j], [0, j + 1]] for j in range(count)]
    rules[zero + 1, state] = dict(pair=[zero + 1, state], agents=end["agents"], wires=wires)
    return state
