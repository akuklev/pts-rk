"""Install direct joins, buffered digit maps and one-way trie descents."""

from copy import deepcopy

from adaptive import stream_copy
from combine import emitter
import joins


def separate(rules, label):
    """Split the uses of 232 on ordinary digits from its radix-copy role."""
    alternate = label(1)

    def redirect(row):
        return [alternate if x == 232 else x for x in row["agents"]]

    for key in [(42, 553), (158, 293), (158, 397)]:
        row = rules[key]
        assert 232 in row["agents"]
        rules[key] = dict(row, agents=redirect(row))
    for x in (59, 19, 63, 95, 96, 97):
        row = rules[x, 232]
        rules[x, alternate] = dict(row, agents=redirect(row), pair=[x, alternate])
        if x in (95, 96, 97):
            del rules[x, 232]


def buffer(rules, tags, label, control, zero):
    """Hold up to two zeros and emit a whole run on the next step."""
    one, end = zero - 1, zero + 1
    count = (tags[control]["arity"] - 1) // 2
    zeros = rules[zero, control]["agents"][1:]
    ones = rules[one, control]["agents"][1:]
    assert len(zeros) == len(ones) == count
    assert all(pair in ((63, 62), (96, 95), (63, 63)) for pair in zip(zeros, ones))
    states = [control, label(2 * count + 1), label(2 * count + 1)]

    for pending, state in enumerate(states):
        if pending:
            # At the terminator, put any waiting zeros before each suffix.
            row = deepcopy(rules[end, control])
            row["pair"] = [end, state]
            for j, digit in enumerate(zeros):
                external = [-1, count + j]
                start = len(row["agents"])
                edge, = [e for e in row["wires"] if external in e]
                edge[edge.index(external)] = [start + pending - 1, 1]
                row["agents"].extend([digit] * pending)
                row["wires"].append([external, [start, 0]])
                row["wires"].extend([[[i, 1], [i + 1, 0]]
                                     for i in range(start, start + pending - 1)])
            rules[end, state] = row

        for bit in (zero, one):
            flush = bit == one or pending == 2
            agents = [states[0 if flush else pending + 1]]
            last = 2 * count + 1
            wires = [[[-1, 0], [0, 0]], [[-1, last], [0, last]]]
            for j, digit in enumerate(zeros):
                wires.append([[-1, j + 1], [0, j + 1]])
                tail = [-1, count + j + 1]
                if flush:
                    for symbol in [digit] * pending + [digit if bit == zero else ones[j]]:
                        wires.append([tail, [len(agents), 0]])
                        tail = [len(agents), 1]
                        agents.append(symbol)
                wires.append([tail, [0, count + j + 1]])
            rules[bit, state] = dict(pair=[bit, state], agents=agents, wires=wires)


def walk(tags, label, emit, node, bit, extra, finish):
    """Keep the rebuilt root and one open child wire during trie descent."""
    # Step has two children. Descend has the remaining key instead.
    # Both carry optional data, the root, the hole and the continuation.
    step, descend, close = label(5 + extra), label(4 + extra), label(3)
    data = range(3, 3 + extra)
    for digit in (63, 62):
        child = 1 if digit == 63 else 2
        sibling = 3 - child
        fork = (21, -1, sibling) if digit == 63 else (21, sibling, -1)
        emit(digit, bit, child, (descend, 0, *data, fork, -1, 3 + extra))
        emit(digit, step, child, (descend, 0, *data, 3 + extra, -1, 5 + extra),
             fork, 4 + extra)
    emit(21, descend, 2, (step, 0, 1, *range(3, 6 + extra)))
    for leaf in (57, 71):
        n = tags[leaf]["arity"]
        tail = 1 + n + extra
        emit(leaf, descend, (leaf, *range(n)),
             (node, *range(n, tail), (close, tail, tail + 1, tail + 2)))
    emit(finish, close, 0, 3, (finish, 2, 1), 4)


def extend(table):
    tags = table["symbols"].copy()
    rules = {tuple(row["pair"]): row for row in table["rules"]}

    def label(arity, positive=False):
        tags.append(dict(arity=arity, positive=positive))
        return len(tags) - 1

    emit = emitter(tags, rules, replace=True)
    joins.install(tags, rules, label, emit, split=True)
    joins.install(tags, rules, label, emit, split=False)
    separate(rules, label)
    for control in (169, 266, 232):
        state = stream_copy(rules, tags, label, control, zero=63)
        buffer(rules, tags, label, state, 63)
    for state in range(799, 807):
        buffer(rules, tags, label, state, 96)
    walk(tags, label, emit, 225, 591, 1, 67)
    walk(tags, label, emit, 248, 208, 1, 21)
    walk(tags, label, emit, 271, 590, 0, 67)
    return dict(table, symbols=tags, rules=[rules[k] for k in sorted(rules)], rule_count=len(rules))
