"""Audit word-entry domains and compare complete open graphs across two-bit passes."""

from itertools import product
from random import Random

from check_pipeline import net, reducer
from combine import wires


def check_entries(union, classes, grouped, source):
    """Trace each affected pair to every ungrouped rule with that image."""
    original = {tuple(r["pair"]): r for r in union["rules"]}
    initial = {tuple(r["pair"]): r for r in grouped["rules"]}
    current = {tuple(r["pair"]): r for r in source["rules"]}

    # Each entry lists all preimages and the first word reader if an
    # extra reaction precedes the scan. Control 404 reads a unary count.
    entries = {
        (58, 404): ([(788, 3887)], None),
        (21, 430): ([(629, 2635)], 2589),
        (56, 430): ([(771, 4681)], 4675),
        (58, 430): ([(788, 4681)], 4675),
        (18, 568): ([(776, 2633)], 2590),
        (56, 673): ([(771, 2319)], 2307),
        (56, 589): ([(771, 2137)], 2118),
        (59, 426): ([(792, 3616)], 3606),
        (58, 662): ([(788, 4536)], 4536),
    }
    for bit, digit in [(56, 771), (58, 788)]:
        for label, srcs in [(298, [4548, 4658]), (316, [4316]), (633, [3817]), (753, [3839])]:
            entries[bit, label] = ([(digit, src) for src in srcs], None)

    def inputs(control):
        return {x for x, y in original if y == control}

    for pair, (expected, first) in entries.items():
        images = sorted((x, y) for x, y in original if (classes[x], classes[y]) == pair)
        assert images == expected, (pair, images)
        assert initial[pair]["agents"] == current[pair]["agents"]
        assert wires(initial[pair]) == wires(current[pair])
        for x, y in images:
            if pair == (58, 404):
                assert inputs(y) == {788, 792}
                continue
            if first is not None:
                assert original[x, y]["agents"][0] == first
            reader = first or y
            assert inputs(reader) == {771, 788, 792}
            assert all(original[d, reader]["agents"][0] == reader for d in (771, 788))

    # Entry 58/662 returns the entire word under 42. A preimage of
    # 56/662 also consumes a different alphabet and must keep its scan.
    assert (771, 2515) in original and (classes[771], classes[2515]) == (56, 662)
    assert {804, 806} <= inputs(2515)
    assert original[792, 4536]["agents"] == [731, 792]
    for digit, frame in [(788, 4530), (771, 4537)]:
        assert original[digit, 4536]["agents"] == [4536, frame]
        assert original[731, frame]["agents"] == [731, digit]

    for control in (1025, 1029, 1030):
        markers = {1026, 1074} if control == 1025 else {1026}
        assert {x for x, y in current if y == control} == {56, 58, 59} | markers
    print(f"Checked {len(entries)} preimage sets and three word relay interfaces")


def word(bits):
    tail = (59,)
    for bit in reversed(bits):
        tail = (56 if bit else 58, tail)
    return tail


def check_passes(source, transformed):
    before, after = map(reducer, (source, transformed))
    count = 0

    def compare(*args):
        nonlocal count
        graph = net(args)
        assert before(graph) == after(graph), args
        count += 1

    for length in range(1, 7):
        for bits in product(range(2), repeat=length):
            x = word(bits)
            for control in (298, 662, 430):
                compare(x, (control, 0))
            compare(x, (316, 0, 1))
            compare((21, x, 0), (430, 1))
            compare((56, x), (589, 0, 1, 2))
            compare((56, x), (673, 0, 1, 2, 3))
            compare((59,), (426, x, 0, 1, 2))
            compare((18, x, word(bits[::-1])), (568, 0))

    # Vary key lengths independently of the counter. Each payload has a
    # distinct open port, so sorting must preserve its position on ties.
    rng = Random(38455)

    def tree(leaves, depth, start):
        if leaves == 1:
            bits = rng.choices(range(2), k=rng.randrange(depth + 5))
            return (18, word(bits), start)
        left = rng.randrange(1, leaves)
        return (157, tree(left, depth, start), tree(leaves - left, depth, start + left))

    for _ in range(100):
        depth = rng.randrange(1, 9)
        branches = tree(rng.randrange(1, 9), depth, 1)
        compare(word([0] * depth), (404, branches, 0))

    # Exercise delayed zero runs, including word endings and relay marks.
    for length in range(7):
        for bits in product(range(2), repeat=length):
            x = word(bits)
            for control in (1029, 1030):
                compare(x, (control, 0, 1, 2))
                compare((1026, x), (control, 0, 1, 2))
            compare(x, (633, 0, 1, 2, 3, 4, 5))
            compare(x, (753, 0, word(bits[::-1]), 1, 2, 3, 4))
            for prefix in (x, (1026, x), (1074, x), (58, (1074, x)), (58, (58, (1074, x)))):
                compare(prefix, (1025, 0, 1))
            y = word(rng.choices(range(2), k=rng.randrange(9)))
            compare((18, x, y), (568, 0))

    for depth in range(1, 11):
        compare(word([0] * depth), (404, (64,), 0))
        for length in range(12):
            key = word(rng.choices(range(2), k=length))
            compare(word([0] * depth), (404, (18, key, 0), 1))
    assert count == 2888
    print(f"Matched {count} open graphs for word copies, radix passes and buffered entries")
