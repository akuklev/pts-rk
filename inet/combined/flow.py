"""Overapproximate which pairs can meet by following possible connections."""

from collections import deque


def possible_pairs(table):
    # All instances of a symbol share the same abstract ports. Each port
    # has two vertices, even for outgoing and odd for incoming flow.
    tags = table["symbols"]
    base, size = [], 0
    for tag in tags:
        base.append(size)
        size += 2 * (1 + tag["arity"])

    # seen[x] is a bit set of positive principals that may reach vertex x.
    seen = [0] * size
    edges = [[] for _ in range(size)]
    pending = deque()
    queued = bytearray(size)

    def visit(x, symbols):
        if symbols & ~seen[x]:
            seen[x] |= symbols
            if not queued[x]:
                pending.append(x)
                queued[x] = 1

    def link(x, y):
        edges[x].append(y)
        visit(y, seen[x])

    def wire(x, y):
        link(x, y ^ 1)
        link(y, x ^ 1)

    # A boundary slot on a replacement represents the wire at a consumed
    # auxiliary port. Its incoming and outgoing directions are reversed.
    def install(row):
        external = [base[t] + 2 * (k + 1)
                    for t in row["pair"] for k in range(tags[t]["arity"])]

        def vertex(i, k):
            return external[k] ^ 1 if i < 0 else base[row["agents"][i]] + 2 * k

        for a, b in row["wires"]:
            wire(vertex(*a), vertex(*b))

    # A negative principal can trigger each rule at most once in this
    # analysis. Installing the rule makes all its connections available.
    waiting = [0] * size
    targets = {}
    for row in table["rules"]:
        p, n = row["pair"]
        assert tags[p]["positive"] and not tags[n]["positive"]
        x = base[n] + 1
        waiting[x] |= 1 << p
        targets[x, p] = row

    reader = table["input"]
    digits = reader["digits"]
    heads = digits + [reader["end"]]
    for head in heads:
        for digit in digits:
            wire(base[head], base[digit] + 2)

    # The answer boundary is open. The other boundary receives any
    # possible stream head, including the end marker for an empty stream.
    controller = reader["controller"]
    for a, b in controller["wires"]:
        if [-1, 0] in (a, b):
            continue
        if b[0] < 0:
            a, b = b, a
        target = base[controller["agents"][b[0]]] + 2 * b[1]
        if a == [-1, 1]:
            for head in heads:
                wire(base[head], target)
        else:
            wire(base[controller["agents"][a[0]]] + 2 * a[1], target)

    for t, tag in enumerate(tags):
        if tag["positive"]:
            visit(base[t], 1 << t)

    pairs = set()
    while pending:
        x = pending.popleft()
        queued[x] = 0
        for y in edges[x]:
            visit(y, seen[x])
        hits = waiting[x] & seen[x]
        waiting[x] ^= hits
        while hits:
            p = (hits & -hits).bit_length() - 1
            hits &= hits - 1
            row = targets[x, p]
            pairs.add(tuple(row["pair"]))
            install(row)
    print(f"Port analysis retained {len(pairs)} of {len(table['rules'])} defined pairs")
    return pairs
