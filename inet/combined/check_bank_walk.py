"""Check ordered bank construction and replay traversals on open port graphs."""

from itertools import product

from bank_walk import BANKS, ENDS, TOKENS, WALK
from check_pipeline import net, reducer, word


def _check_forest(reduce):
    # Start at the forest entry. A distinct six-bit word identifies each
    # position, so exchanging two leaves also changes the reference graph.
    for size in range(34):
        leaves = [(60, word(tuple(map(int, f"{i:06b}")), 93)) for i in range(size)]
        forest = (94,)
        for leaf in reversed(leaves):
            forest = (16, leaf, forest)
        while len(leaves) > 1:
            pairs = [(16, a, b) for a, b in zip(leaves[::2], leaves[1::2])]
            if len(leaves) % 2:
                pairs.append(leaves[-1])
            leaves = pairs
        tree = leaves[0] if leaves else (60, (56,))
        assert reduce(net((forest, (247, 0)))) == reduce(net(((38, tree), 0))), size


def _shapes(leaves):
    """Enumerate all binary bracketings, preserving the left-to-right order."""
    if len(leaves) == 1:
        yield leaves[0]
    for i in range(1, len(leaves)):
        for left in _shapes(leaves[:i]):
            for right in _shapes(leaves[i:]):
                yield (16, left, right)


def _banks(mark, digits):
    one, zero, triple = digits
    yield (mark, (56,))  # Only the empty bank contains a blank.
    for n in range(1, 4):
        for bits in product(range(2), repeat=n):
            yield (mark, word(bits, zero))
    for suffix in [(), (1,), (1, 0)]:
        yield (mark, (triple, word(suffix, zero)))
    yield (mark, (one, (triple, word((0,), zero))))
    yield (mark, (triple, (triple, word((), zero))))

    # Vary the shape around the two scheduled levels and exercise both
    # directions of the walk with distinguishable leaves.
    leaves = [(mark, (triple, word((1,), zero))), (mark, (triple, word((1, 0), zero)))]
    leaves.extend((mark, word(bits, zero)) for bits in product(range(2), repeat=2))
    for n in range(2, 7):
        yield from _shapes(leaves[:n])


def _walk(tree, token, end):
    # Leave only the accumulator and final reply open. Connect the rebuilt
    # tree (slot 3) to the collector (slot 2) before the first reduction.
    nodes, edges = net((tree, (WALK, (token, 0), (end, 2, 1), 3)))
    peer = dict(edges + [(v, u) for u, v in edges])
    a, b = (-1, 2), (-1, 3)
    edges = [edge for edge in edges if a not in edge and b not in edge]
    edges.append((peer[a], peer[b]))
    return nodes, edges


def check_bank_walk(before, after):
    reference, transformed = map(reducer, (before, after))
    _check_forest(transformed)
    walks = conversions = calls = 0
    for bank, end in zip(BANKS, ENDS, strict=True):
        mark, states, _, entries, digits = bank
        for tree in _banks(mark, digits):
            for state, token in zip(states, TOKENS, strict=True):
                expected = reference(net((tree, (state, 0, 1))))
                assert transformed(_walk(tree, token, end)) == expected, (tree, state)
                walks += 1
            if mark == 60:
                graph = net((tree, (381, 0)))
                assert transformed(graph) == reference(graph), tree
                conversions += 1

        # Enter through every real caller as well. This checks which cycle
        # starts, where the accumulator comes from and who receives the reply.
        for words in [("000", "001", "010", "011"), ("000111", "000000", "100000", "000000")]:
            a, b, c, d = [(mark, word(tuple(map(int, bits)), digits[1])) for bits in words]
            tree = (16, (16, a, b), (16, c, d))
            for tag, control in entries:
                graph = net(((tag, tree), (control, 0)))
                assert transformed(graph) == reference(graph), (tag, control, tree)
                calls += 1
    assert (walks, conversions, calls) == (1344, 84, 12)
    print("Checked 34 forests,", walks, "walks,", conversions, "conversions and", calls, "calls")
