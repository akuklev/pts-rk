"""Generate direct sibling joins for partition trees and radix requests."""

from itertools import product


def partition(left, right):
    """Combine the two buckets separately. Label 64 denotes no buckets."""
    if left[0] == 64:
        return right
    if right[0] == 64:
        return left

    def buckets(term):
        tag, *items = term
        if tag == 41:
            return items[0], None
        if tag == 42:
            return None, items[0]
        return items

    def concatenate(x, y):
        if x is None:
            return y
        return x if y is None else (157, x, y)

    first, second = map(concatenate, buckets(left), buckets(right))
    if second is None:
        return 41, first
    if first is None:
        return 42, second
    return 20, first, second


def request(left, right):
    """Choose the rightmost nonempty tag and retain both subtrees."""
    x, a = left
    y, b = right
    return (x if y == 71 else y), ({41: 21, 42: 20, 71: 24}[x], a, b)


def install(tags, rules, label, emit, *, split):
    """Route two halves of the parent's mode through opposite children."""
    if split:
        alphabet, join, branches, modes = (41, 42, 20, 64), partition, (157,), (618,)
    else:
        alphabet, join = (41, 42, 71), request
        branches, modes = (20, 21, 24), (794, 797, 567, 662, 554)
    arity = {x: tags[x]["arity"] for x in alphabet}
    # A mode is two bits. The high bit sets polarity, the low bit carries
    # the routing code. Each packet has one auxiliary for its return wire.
    replies = {(q, x): label(arity[x] + 1, q >= 2) for x in alphabet for q in range(4)}

    def packet(q, payload, wire):
        tag, *fields = payload
        return (replies[q, tag], *fields, wire)

    for x, y in product(alphabet, repeat=2):
        # The right reply is positive. Its fields precede the left ones.
        j = arity[y]
        right = (y, *range(j))
        left = (x, *range(j, j + arity[x]))
        emit(y, replies[0, x], join(left, right), j + arity[x])
        # A routed right packet carries the extra wire after its fields.
        left = (x, *range(j + 1, j + 1 + arity[x]))
        for q in range(4):
            emit(replies[2 + q % 2, y], replies[q // 2, x],
                 packet(q, join(left, right), j), j + 1 + arity[x])

    child = {(mode, q): label(2) for mode in modes for q in range(4)}
    for mode in modes:
        for branch in branches:
            left, control, right = rules[branch, mode]["agents"]
            assert control == (290 if split else 271)
            # One wire connects the children. The left carries the parent
            # destination and the right carries the extra wire, if present.
            emit(branch, mode, 0, (child[left, 0], -1, 2), 1, (right, -1))
            for q in range(4):
                emit(branch, child[mode, q],
                     0, (child[left, q // 2], -1, 2), 1, (child[right, 2 + q % 2], -1, 3))

    def leaf(control, q):
        read = label(3)
        for digit in (56, 58, 59):
            j = tags[digit]["arity"]
            tail = 0 if j else (59,)
            if control == 645:
                payload = (42 if digit == 56 else 41, (18, tail, j))
            elif control == 245:
                payload = (71, (22, tail, j))
            else:
                assert control == 262
                payload = (71, (23 if digit == 56 else 25, tail, j))
            emit(digit, read, packet(q, payload, j + 2), j + 1)
        return read

    for q in range(4):
        read = leaf(645, q)
        if split:
            emit(64, child[618, q], packet(q, (64,), 1), 0)
            emit(18, child[618, q], 0, (read, 1, 2, 3))
            continue
        readers = {645: read, 245: leaf(245, q), 262: leaf(262, q)}
        for mode in modes:
            for tag in (18, 22, 23, 25):
                agents = rules[tag, mode]["agents"]
                if len(agents) == 1:
                    emit(tag, child[mode, q], 0, (readers[agents[0]], 1, 2, 3))
                else:
                    assert agents[0] == 71 and len(agents) in (2, 3)
                    tail = 1 if len(agents) == 2 else (agents[2], 1)
                    emit(tag, child[mode, q], packet(q, (71, (agents[1], 0, tail)), 3), 2)
