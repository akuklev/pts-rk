"""Compress runs of left children with absent right siblings.

The first two walks insert into a trie. The third only looks up a key.
Each direction agent has a parent wire and two wires to the next turn.
"""

from combine import emitter
from unary import contract


# Walk -> (go left, go right). Labels precede the final renumbering.
TURNS = {153: (402, 357), 188: (402, 357), 175: (508, 564)}
FORK, EMPTY, ERASE = 18, 54, 195


def install(tags, rules):
    """Install two unary trie constructors and two three-turn controls."""
    emit = emitter(tags, rules, replace=True)
    left, three, insert, lookup = range(len(tags), len(tags) + 4)
    tags.extend([dict(positive=True, arity=1) for _ in range(2)])
    tags.extend([dict(positive=False, arity=3) for _ in range(2)])
    arity = [t["arity"] for t in tags]

    # left(x) denotes FORK(x, EMPTY). An insertion at an empty trie
    # creates an empty child and keeps the right sibling implicit.
    emit(EMPTY, 402, (EMPTY,), 1, 0, (left, 2))
    emit(left, ERASE, 0, (ERASE, 1))
    for turn in (402, 508):
        emit(left, turn, 0, 2, 1, (left, 3))
    for turn in (357, 564):
        emit(left, turn, (EMPTY,), 2, 1, (FORK, 0, 3))
    emit(left, 189, 1, (156, 0, (EMPTY,), 2, 3))
    emit(left, 220, 1, (403, 0, (EMPTY,), 2))
    emit(left, 202, 1, (600, (175, 0, (EMPTY,), 2, 3)))

    def first_turn(x, y, node, control):
        # The replacement exposes a known active pair. Do its first
        # interaction here, retaining all other open boundary positions.
        row = rules[x, y]
        i, j = (row["agents"].index(k) for k in (node, control))
        rules[x, y] = contract(row, i, j, rules[node, control], arity)

    # At an empty subtree, inserting three levels creates one constructor.
    # A lookup returns the empty subtree without changing it.
    emit(EMPTY, insert, (EMPTY,), 1, 0, (three, 2))
    emit(EMPTY, lookup, (EMPTY,), 1, 0, 2)
    for request, turn in ((insert, 402), (lookup, 508)):
        emit(three, request, 0, 2, 1, (three, 3))
        for x in (FORK, left):
            n = arity[x]
            emit(x, request, (x, *range(n)),
                 (turn, n, (turn, -1, (turn, -2, n + 1, n + 2), -2), -1))
            first_turn(x, request, x, turn)

    emit(three, ERASE, 0, (ERASE, 1))
    for y in (402, 357, 508, 564, 189, 220, 202):
        emit(three, y, (left, (left, (left, 0))), (y, *range(1, arity[y] + 1)))
        first_turn(three, y, left, y)
    return {153: insert, 188: insert, 175: lookup}
