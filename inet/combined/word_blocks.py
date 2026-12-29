"""Keep copied word suffixes private to block operations.

Labels refer to the guarded reader table before symbol sharing. Only the
first digit of a copied word is exposed immediately. A marker announces a
nonempty suffix encoded in groups of three bits. Each marker is consumed
once, even when the remaining suffix has many blocks.
"""

from itertools import product

from combine import emitter
from trie_paths import TURNS, install


ZERO, ONE, END, ZEROS = 60, 59, 61, 527
TRIPLE = (ZERO,) * 3
COPY, ERASE, DISCARD, APPEND = 475, 195, 418, 352
ENTRIES = (376, 379, 528, 385, 390)


def path(digits, tail):
    for digit in reversed(digits):
        tail = (digit, tail)
    return tail


def turns(walk, bits, three):
    if bits == TRIPLE:
        return (three[walk],)
    left, right = TURNS[walk]
    return tuple(left if b == ZERO else right for b in bits)


def route(steps, terminal, walk, packed, arity):
    """Emit the turns in order and put the continuation at their open end."""
    parent, reply = (0, 1) if terminal else (1, 2)
    terms = []
    for i, step in enumerate(steps):
        child = -2 * (len(steps) - i)
        terms.extend((parent, (step, reply, child, child - 1)))
        parent, reply = child, child - 1
    if not terminal:
        terms.extend((0, (packed, parent, reply, *range(3, arity + 1))))
    elif walk == 153:
        terms.extend((parent, (189, (END,), 2, (301, 3, reply, 4))))
    elif walk == 188:
        terms.extend((parent, (202, (END,), 2, (478, 3, reply, 4))))
    else:
        assert walk == 175
        terms.extend((parent, (220, (END,), (301, 2, reply, 3))))
    return terms


def guard(rules, check, marker, empty):
    """Start a copy with two markers only when there is a digit left."""
    for control in ENTRIES:
        for digit in (ZERO, ONE):
            row = rules[digit, control]
            assert row["agents"].count(COPY) == 1
            agents = [check if a == COPY else a for a in row["agents"]]
            rules[digit, control] = dict(row, agents=agents)

    # Reuse the empty buffer transition. For a nonempty input, interpose
    # a unary marker between each result and the caller's output wire.
    rules[END, check] = dict(rules[END, empty], pair=[END, check])
    for digit in (ZERO, ONE, ZEROS, marker):
        row = rules[digit, empty]
        agents = row["agents"] + [marker, marker]
        first = len(row["agents"])

        def output(port):
            if port[0] == -1 and port[1] in (1, 2):
                return [first + port[1] - 1, 1]
            return port

        wires = [[output(a), output(b)] for a, b in row["wires"]]
        wires.extend([[[-1, j + 1], [first + j, 0]] for j in range(2)])
        rules[digit, check] = dict(pair=[digit, check], agents=agents, wires=wires)


def pack_words(narrow):
    tags = narrow["symbols"].copy()
    assert len(tags) == 619
    rules = {tuple(r["pair"]): r for r in narrow["rules"]}
    consumers = {y for x, y in rules if x in (ZERO, ONE, ZEROS)}
    emit = emitter(tags, rules, replace=True)

    def label(arity, positive=False):
        tags.append(dict(positive=positive, arity=arity))
        return len(tags) - 1

    marker = label(1, True)
    copy, erase, discard, decode = label(2), label(1), label(1), label(1)
    buffers = {w: label(2) for n in range(3) for w in product((ZERO, ONE), repeat=n)}
    codes = {w: label(1, True) for w in product((ZERO, ONE), repeat=3)}
    ends = {w: label(0, True) if w else END for w in buffers}
    walks = {y: label(tags[y]["arity"]) for y in TURNS}
    three = install(tags, rules)
    pending = label(2)
    ends[TRIPLE] = label(0, True)
    send, check = label(2), label(2)
    empty = buffers[()]

    def duplicate(digit, state, block, next_state):
        emit(digit, state, 0, (next_state, -1, -2), 1, (block, -1), 2, (block, -2))

    # A buffer holds zero, one or two unissued digits. Exactly three
    # zeros can also wait one step, to absorb a following terminator.
    for prefix, state in buffers.items():
        emit(END, state, 0, (ends[prefix],), 1, (ends[prefix],))
        for digit in (ZERO, ONE, ZEROS):
            bits = prefix + (TRIPLE if digit == ZEROS else (digit,))
            if bits == TRIPLE:
                emit(digit, state, 0, (pending, 1, 2))
            elif len(bits) < 3:
                emit(digit, state, 0, (buffers[bits], 1, 2))
            else:
                duplicate(digit, state, codes[bits[:3]], buffers[bits[3:]])
    stop = ends[TRIPLE]
    emit(END, pending, 0, (stop,), 1, (stop,))
    for digit, state in ((ZERO, buffers[(ZERO,)]), (ONE, buffers[(ONE,)]),
                         (ZEROS, pending), (marker, copy)):
        duplicate(digit, pending, codes[TRIPLE], state)

    # A marker facing an ordinary control decodes onto the original
    # wire. An empty buffer can copy another private stream directly.
    direct = {ERASE: erase, DISCARD: discard, APPEND: send, empty: copy, **walks}
    for control in consumers | set(buffers.values()):
        ports = range(1, tags[control]["arity"] + 1)
        if control in direct:
            emit(marker, control, 0, (direct[control], *ports))
        else:
            emit(marker, control, 0, (decode, (control, *ports)))
    guard(rules, check, marker, empty)

    # Appending preserves a public zero triple. A general decoder exposes
    # the constituent digits to consumers that require individual bits.
    emit(ZEROS, APPEND, 0, (APPEND, 1, -1), 2, (ZEROS, -1))
    for bits, block in codes.items():
        duplicate(block, copy, block, copy)
        emit(block, erase, 0, (erase, 1))
        emit(block, discard, 0, (discard, 1))
        emit(block, decode, 0, (decode, -1), 1, path(bits, -1))
        public = (ZEROS,) if bits == TRIPLE else bits
        emit(block, send, 0, (send, 1, -1), 2, path(public, -1))
    for bits, block in ends.items():
        emit(block, copy, 0, (block,), 1, (block,))
        emit(block, erase, 0, (145,))
        emit(block, discard, 0, (END,))
        public = (ZEROS,) if bits == TRIPLE else bits
        emit(block, decode, 0, path(public, (END,)))
        emit(block, send, 1, path(public, 0))

    for walk, packed in walks.items():
        arity = tags[walk]["arity"]
        emit(ZEROS, walk, *route((three[walk],), False, walk, walk, arity))
        for terminal, labels in ((False, codes), (True, ends)):
            for bits, block in labels.items():
                steps = turns(walk, bits, three)
                emit(block, packed, *route(steps, terminal, walk, packed, arity))

    return dict(narrow, symbols=tags, rules=[rules[p] for p in sorted(rules)],
                rule_count=len(rules))
