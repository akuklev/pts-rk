"""Overlap leaf scans, stream word appends and fork the tree eraser.

Numbers refer to the table after wire cuts, before the final renaming.
Each new negative control initially has a private symbol. The graph checks
can therefore distinguish its role even when two controls share an arity.
"""

from combine import emitter, interface, rename


# How the return through 370 selects the next leaf's control.
STATES = {72: 366, 38: 367, 71: 377, 70: 246, 69: 157, 68: 401}
BASE_SYMBOLS = 609


def unary_chain(row, tags):
    """Read the negative path from input tail to continuation, in wire order."""
    peer = {}
    for u, v in row["wires"]:
        peer[tuple(u)] = tuple(v)
        peer[tuple(v)] = tuple(u)
    stack = []
    i, p = peer[-1, 0]
    while i >= 0:
        assert len(stack) < len(row["agents"])
        tag = row["agents"][i]
        assert p == 0 and tags[tag] == dict(positive=False, arity=1)
        stack.append(tag)
        i, p = peer[i, 1]
    assert (i, p) == (-1, 1) and len(stack) == len(row["agents"])
    return stack


def traverse(table):
    """Replace five entry reactions and supply the controls they call."""
    tags = table["symbols"].copy()
    assert len(tags) == BASE_SYMBOLS
    rules = {tuple(r["pair"]): r for r in table["rules"]}
    assert len(rules) == table["rule_count"]
    emit = emitter(tags, rules, replace=True)

    def label(arity):
        tags.append(dict(positive=False, arity=arity))
        return len(tags) - 1

    def reuse(mark, old, new):
        assert tags[old] == tags[new] and (mark, new) not in rules
        rules[mark, new] = dict(rules[mark, old], pair=[mark, new])

    wait, send = label(2), label(2)
    emit(61, wait, 0, 1)

    # Each append emits an open list. Join the two parts where the
    # terminator would have been. A packed zero must restore exactly
    # the three ordinary digits built by three returns through 365.
    for digit in (59, 60):
        emit(digit, send, 0, (send, 1, -1), 2, (digit, -1))
    emit(527, send, 0, (send, 1, -1), 2, (60, (60, (60, -1))))
    emit(61, send, 0, 1)
    emit(17, 426, 3, (send, 0, -1), 2, (send, -1, -2),
         6, (202, (59, -2), 4, (307, 5, 1, 7, 8)))
    emit(17, 427, 0, (send, 1, -1), 2, (send, -1, -2),
         5, (202, (60, -2), 3, (307, 4, 6, 7, 8)))

    first0, first1 = label(1), label(1)
    walk, leaf0, leaf1 = label(3), label(3), label(3)

    def frames(mark, state, end):
        scan, *stack = unary_chain(rules[mark, state], tags)
        assert scan == 375
        for tag in reversed(stack):
            end = (tag, end)
        return end

    # Both children can start scanning. The left answer selects the
    # right state. Its data flows separately to the waiting fork 369.
    emit(16, walk, 0, (walk, 2, 3, -1), 1, (walk, -1, -2, (369, -2, 4)))
    for mark, leaf in [(60, leaf0), (59, leaf1)]:
        emit(mark, walk, 0, (375, -1), 1, (leaf, 2, -1, 3))
        for answer, state in STATES.items():
            emit(answer, leaf, 0, 1, 2, frames(mark, state, 3))

    # Along the first descent and at the first two levels of each
    # right subtree, release the right child only on the left return.
    # This bounds the number of scans started together near the root.
    latch = label(3)
    for answer in STATES:
        emit(answer, latch, 1, 2, 3, (answer, 0))
    prev = walk
    for _ in range(2):
        stage = label(3)
        for tag in (59, 60):
            reuse(tag, walk, stage)
        emit(16, stage, 0, (prev, 2, 3, (latch, 1, -1, -2)),
             -1, (prev, -2, -3, (369, -3, 4)))
        prev = stage

    # The first word has no predecessor. Its initial state is already
    # known. Copy just the two entry rows whose agents change.
    for pair, first, state, mark in [((38, 251), first0, 366, 60), ((68, 245), first1, 367, 59)]:
        agents = rules[pair]["agents"].copy()
        assert agents.count(state) == 1 and tags[first] == tags[state]
        agents[agents.index(state)] = first
        rules[pair] = dict(rules[pair], agents=agents)
        emit(16, first, 0, (first, (latch, 1, -1, -2)),
             -1, (prev, -2, -3, (369, -3, 2)))
        emit(mark, first, 0, (375, frames(mark, state, 1)))

    # At a 418 fork, first erase the left subtree, then use 399 to
    # start the right subtree. At the left child's fork start both
    # erasers and use wait to forward the right token after the left.
    child = label(1)
    reuse(59, 418, child)
    emit(16, child, 0, (418, (wait, -1, 2)), 1, (418, -1))
    emit(16, 418, 0, (child, (399, 1, 2)))
    return dict(table, symbols=tags, rules=[rules[k] for k in sorted(rules)], rule_count=len(rules))


def assign(table):
    """Give each added control a compatible symbol with disjoint partners."""
    tags = table["symbols"]
    public = interface(table)
    domains = [set() for _ in tags]
    for row in table["rules"]:
        x, y = row["pair"]
        assert x < BASE_SYMBOLS and tags[x]["positive"] and not tags[y]["positive"]
        domains[y].add(x)
    names = list(range(BASE_SYMBOLS))
    for k in range(BASE_SYMBOLS, len(tags)):
        options = [j for j in range(BASE_SYMBOLS)
                   if tags[j] == tags[k] and j not in public and domains[k].isdisjoint(domains[j])]
        assert options, ("no disjoint control available", k)
        j = min(options, key=lambda x: (len(domains[x]), x))
        names.append(j)
        domains[j].update(domains[k])
    result = rename(table, dict(enumerate(names)), table["rules"])
    print("New roles", names[BASE_SYMBOLS:])
    assert result["rule_count"] == table["rule_count"]
    return result
