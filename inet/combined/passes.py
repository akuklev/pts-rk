"""Two radix bits per pass and streaming word constructors for the library."""

from copy import deepcopy

from combine import emitter
from fanout import NIL, zeros
from unary import contract


ZERO, ONE, END = 58, 56, 59
TRIPLE = 3


def word_copies(label, emit, rules):
    """Fill several independent suffixes during one left-to-right scan."""
    duplicate = 1025
    append, twice, three, reverse = map(label, (2, 4, 4, 3))

    def copies(control, inputs, tails, digits):
        # The first 'inputs' ports carry suffixes. Each remaining output
        # ends in a fixed terminator or one of these suffixes.
        outputs = len(tails)
        arity = inputs + outputs
        states = [control] + [label(arity) for _ in range(TRIPLE - 1)]
        for pending, state in enumerate(states):
            finish = []
            for slot, tail in enumerate(tails, start=inputs):
                finish.extend((slot, zeros(pending, tail)))
            emit(END, state, *finish)

            for digit in digits:
                if digit == ZERO and pending + 1 < TRIPLE:
                    emit(ZERO, state, 0, (states[pending + 1], *range(1, arity + 1)))
                    continue
                # Flush earlier zeros before a mark, a one or the third zero.
                holes = range(-1, -1 - outputs, -1)
                writes = []
                for slot, hole in enumerate(holes, start=1 + inputs):
                    writes.extend((slot, zeros(pending, (digit, hole))))
                emit(digit, state, 0, (control, *range(1, 1 + inputs), *holes), *writes)

    # The relay can also copy unary counter and sentinel marks.
    copies(duplicate, 0, (NIL, NIL), [x for x, y in rules if y == duplicate and x != END])
    copies(append, 1, (0,), (ONE, ZERO))
    copies(twice, 2, (0, 1), (ONE, ZERO))
    copies(three, 1, (NIL, 0, NIL), (ONE, ZERO))

    # Expose the result constructor immediately. Returned words fill the
    # holes, denoted by negative integers, while their consumers proceed.
    for digit in (ONE, ZERO):
        emit(digit, reverse, 0, (reverse, (digit, 1), -1, 3), 2, (digit, -1))
        for control in (430, 298):
            emit(digit, control, 0, (duplicate, -1, -2), 1, (20, (digit, -1), (digit, -2)))
        emit(digit, 316, 0, (twice, NIL, 1, -1, -2), 2, (20, (digit, -1), (digit, -2)))
    emit(END, reverse, 1, NIL, 0, 2)
    emit(21, 430, 0, (twice, NIL, 1, -1, -2), 2, (41, (18, (ONE, -1), zeros(2, -2))))
    emit(18, 568, 0, (reverse, NIL, -1, -2), 1, (three, -1, -3, -4, -5),
         2, (20, (18, (ZERO, -3), (ONE, (ZERO, -4))), (18, -5, -2)))
    emit(ONE, 673, 0, (twice, 1, 2, -1, -2), 3, (659, -1, -2, 4))
    emit(ONE, 589, 0, (twice, 1, 2, -1, -2), 3, (41, (18, -1, -2)))
    emit(END, 426, 0, (append, 1, -1), 3, (41, (18, 2, -1)))
    # Only the zero entry is guaranteed to read a complete binary word.
    emit(ZERO, 662, 1, (42, (ZERO, 0)))


def fork(left, right):
    """Join two nonempty subtrees, skipping absent children."""
    if left is None:
        return right
    if right is None:
        return left
    return (157, left, right)


def fields(mask, start):
    """Locate each of four buckets among the nonempty packet fields."""
    slots = iter(range(start, start + mask.bit_count()))
    return [next(slots) if mask & (1 << i) else None for i in range(4)]


def partition(label, emit):
    peek, walk, read, join, resume = map(label, (2, 1, 2, 2, 2))
    packets = [label(mask.bit_count(), True) for mask in range(16)]

    # A single remaining count selects one ordinary binary partition.
    # Otherwise consume two counts and distribute a walk over the tree.
    emit(ZERO, 404, 0, (peek, 1, 2))
    emit(END, peek, 0, (618, (272, NIL, 1)))
    emit(ZERO, peek, 1, (walk, (resume, 0, 2)))
    emit(157, walk, 0, (walk, (join, -1, 2)), 1, (walk, -1))
    emit(64, walk, 0, (packets[0],))
    emit(18, walk, 0, (read, 1, 2))

    # At a leaf the low bit arrives first. Missing key bits count as zero.
    for low, digit in enumerate((ZERO, ONE)):
        second = label(2)
        emit(digit, read, 0, (second, 1, 2))
        for high, following in enumerate((ZERO, ONE)):
            bucket = low + 2 * high
            emit(following, second, 2, (packets[1 << bucket], (18, 0, 1)))
        emit(END, second, 1, (packets[1 << low], (18, NIL, 0)))
    emit(END, read, 1, (packets[1], (18, NIL, 0)))

    for mask, left in enumerate(packets):
        # Park the left packet at the right principal. Pair corresponding
        # buckets, keeping left records before right ones in every bucket.
        size = mask.bit_count()
        parked = label(size + 1)
        emit(left, join, size, (parked, *range(size), size + 1))
        for other, right in enumerate(packets):
            k = other.bit_count()
            buckets = map(fork, fields(mask, k), fields(other, 0))
            result = (packets[mask | other], *(x for x in buckets if x is not None))
            emit(right, parked, size + k, result)

        # At the root, match the shape of two successive binary passes.
        a, b, c, d = fields(mask, 0)
        tree = fork(fork(a, b), fork(c, d)) if mask else (64,)
        emit(left, resume, size, (404, tree, size + 1))


def prepend_zero(previous, digit, row, arity):
    """Precompute a zero step followed by the buffered suffix reaction."""
    graph = deepcopy(previous)
    i = len(graph["agents"])
    graph["agents"].append(digit)
    for edge in graph["wires"]:
        for end in edge:
            if end == [-1, 0]:
                end[:] = [i, 0]
            elif end[0] == -1 and digit == END:
                end[1] -= 1
    if digit != END:
        graph["wires"].append([[i, 1], [-1, 0]])
    return contract(graph, i, 0, row, arity)


def buffered_accumulators(label, emit, rules, tags):
    arity = [tag["arity"] for tag in tags]
    for control in (1030, 1029, 633, 753):
        width = arity[control]
        states = [control] + [label(width) for _ in range(TRIPLE - 1)]
        previous = rules[ZERO, control]
        assert previous["agents"][0] == control
        for pending, state in enumerate(states):
            if pending + 1 < TRIPLE:
                emit(ZERO, state, 0, (states[pending + 1], *range(1, width + 1)))
            if pending == 0:
                continue
            for digit in (END, ONE, ZERO):
                if digit == ZERO and pending + 1 < TRIPLE:
                    continue
                row = previous if digit == ZERO else rules[digit, control]
                for _ in range(pending):
                    row = prepend_zero(previous, digit, row, arity)
                rules[digit, state] = dict(row, pair=[digit, state])


def passes(table):
    tags = table["symbols"].copy()
    rules = {tuple(r["pair"]): r for r in table["rules"]}
    emit = emitter(tags, rules, replace=True)

    def label(arity, positive=False):
        tags.append(dict(positive=positive, arity=arity))
        return len(tags) - 1

    word_copies(label, emit, rules)
    partition(label, emit)
    buffered_accumulators(label, emit, rules, tags)
    return dict(table, symbols=tags, rules=[rules[k] for k in sorted(rules)], rule_count=len(rules))
