"""Implement the grouped rules with at most eight ports and eight output agents."""

from collections import defaultdict
from itertools import combinations

from combine import interface


LIMIT = 8


def cut(row):
    """Choose the deferred subgraph with the fewest crossing wires."""
    n = len(row["agents"])
    # The xor of the incident edges cancels both ends of internal wires.
    masks = [0] * n
    for bit, wire in enumerate(row["wires"]):
        for i, _ in wire:
            if i >= 0:
                masks[i] ^= 1 << bit

    def width(subset):
        edges = 0
        for i in subset:
            edges ^= masks[i]
        return edges.bit_count()

    # Leave space for one active pair. If both parts cannot fit, keep
    # six agents in the first part and split the rest recursively.
    least = n + 2 - LIMIT
    return min((width(subset), subset)
               for k in range(least, max(least, LIMIT) + 1)
               for subset in combinations(range(n), k))


def pack(row, prefix, carrier):
    """Move the last eight auxiliaries of each wide output onto its carrier."""
    agents = row["agents"].copy()
    wires = []
    moved = {}
    for i, label in enumerate(row["agents"]):
        if label in prefix:
            first = prefix[label] + 1
            j = len(agents)
            agents.append(carrier)
            wires.append([[i, first], [j, 0]])
            for k in range(LIMIT):
                moved[i, first + k] = [j, k + 1]
    wires.extend([[moved.get(tuple(p), p) for p in wire] for wire in row["wires"]])
    return dict(row, agents=agents, wires=wires)


def build_early(row, split, tail, free, code, tags):
    """The unique boundary of size 17 needs one constructor in the first step."""
    # The carrier supplies eight fields. Among the nine other slots, two
    # feed one binary constructor. Pass its principal and seven free slots.
    assert len(free) == LIMIT + 1
    slots = {k: i + int(i >= split) for i, k in enumerate(free)}
    peer = {}
    for u, v in row["wires"]:
        peer[tuple(u)] = tuple(v)
        peer[tuple(v)] = tuple(u)

    def exposed(port):
        i, k = peer[port]
        return i == -1 and k in slots

    node = next(i for i, t in enumerate(row["agents"])
                if tags[t]["arity"] == 2 and exposed((i, 1)) and exposed((i, 2)))
    a, b = peer[node, 1][1], peer[node, 2][1]
    taken = {(node, 1), (node, 2)}
    remain = [k for k in free if k not in (a, b)]
    first = [[[0, 0], [-1, split]], [[1, 1], [-1, slots[a]]],
             [[1, 2], [-1, slots[b]]], [[0, LIMIT], [1, 0]]]
    first.extend([[[0, i + 1], [-1, slots[k]]] for i, k in enumerate(remain)])
    front = dict(pair=row["pair"], agents=[code, row["agents"][node]], wires=first)

    def port(i, k):
        if i < 0:
            return [-1, (tail + remain).index(k)]
        if i == node:
            assert k == 0
            return [-1, 2 * LIMIT - 1]
        return [i - int(i > node), k]

    agents = row["agents"].copy()
    agents.pop(node)
    wires = [[port(*p) for p in wire] for wire in row["wires"]
             if taken.isdisjoint(map(tuple, wire))]
    return front, agents, wires


def unpack(row, arity, prefix, carrier, receive, tags):
    """Send a receiver to the carrier and restore the old boundary order."""
    x, y = row["pair"]
    if x not in prefix and y not in prefix:
        return [row]
    assert not (x in prefix and y in prefix)
    total = arity[x] + arity[y]
    split = prefix[x] if x in prefix else total - LIMIT
    tail = list(range(split, split + LIMIT))
    free = [k for k in range(total) if k not in tail]
    code = receive(carrier, min(len(free), LIMIT))
    if len(free) > LIMIT:
        front, agents, wires = build_early(row, split, tail, free, code, tags)
    else:
        # The old carrier position now meets the receiver's principal.
        # All other slots lead to successive auxiliaries of the receiver.
        ports = list(range(1, len(free) + 1))
        ports.insert(split, 0)
        first = [[[-1, j], [0, port]] for j, port in enumerate(ports)]
        front = dict(pair=row["pair"], agents=[code], wires=first)
        order = {k: [-1, i] for i, k in enumerate(tail + free)}
        agents = row["agents"]
        wires = [[[i, k] if i >= 0 else order[k] for i, k in wire] for wire in row["wires"]]
    return [front, dict(pair=[carrier, code], agents=agents, wires=wires)]


def lower(source):
    arity = [t["arity"] for t in source["symbols"]]
    prefix = {x: a - LIMIT for x, a in enumerate(arity) if a > LIMIT}
    public = interface(source)
    assert not public.intersection(prefix)
    tags = source["symbols"].copy()
    for x, n in prefix.items():
        assert n < LIMIT
        tags[x] = dict(tags[x], arity=n + 1)
    carrier = len(tags)
    tags.extend(dict(positive=True, arity=k) for k in (LIMIT, 0, 1))

    # Each new positive label sees only its own receivers. Within a label
    # we need distinct negative codes, all with the required arities.
    codes = defaultdict(list)
    for i, tag in enumerate(tags):
        if i not in public and not tag["positive"]:
            codes[tag["arity"]].append(i)
    issued = defaultdict(int)

    def receive(label, n):
        i = issued[label, n]
        issued[label, n] += 1
        return codes[n][i]

    continuations = {}

    def stage(row):
        if len(row["agents"]) <= LIMIT:
            return [row]
        width, deferred = cut(row)
        left, right = {}, {}
        for j in range(len(row["agents"])):
            side = right if j in deferred else left
            side[j] = len(side)

        # The trigger has one auxiliary precisely for a nine-wire cut.
        # The negative code carries the remaining open wires.
        h = len(left)
        extra = max(0, width - LIMIT)
        assert extra <= 1
        trigger = carrier + 1 + extra
        first = [row["agents"][j] for j in left]
        second = [row["agents"][j] for j in right]
        links = [[[h, 0], [h + 1, 0]]]
        wires = []
        left[-1] = -1
        used = 0
        for (i, p), (j, q) in row["wires"]:
            if i in left and j in left:
                links.append([[left[i], p], [left[j], q]])
            elif i in right and j in right:
                wires.append([[right[i], p], [right[j], q]])
            else:
                if i in right:
                    i, j, p, q = j, i, q, p
                slot = [h, 1] if used < extra else [h + 1, used + 1 - extra]
                links.append([[left[i], p], slot])
                wires.append([[-1, used], [right[j], q]])
                used += 1
        assert used == width

        # Identical deferred graphs use a single rule. Wire order fixes
        # the numbering of the cut, so include it in the key.
        key = tuple(second), tuple((tuple(a), tuple(b)) for a, b in wires)
        outputs = []
        if key not in continuations:
            code = receive(trigger, width - extra)
            continuations[key] = code
            outputs = stage(dict(pair=[trigger, code], agents=second, wires=wires))
        first.extend([trigger, continuations[key]])
        return [dict(pair=row["pair"], agents=first, wires=links)] + outputs

    rows = []
    for row in source["rules"]:
        packed = pack(row, prefix, carrier)
        for part in unpack(packed, arity, prefix, carrier, receive, tags):
            rows.extend(stage(part))
    return dict(source, symbols=tags, rule_count=len(rows),
                rules=sorted(rows, key=lambda r: r["pair"]))
