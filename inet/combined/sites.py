"""Refine symbol flow by distinguishing occurrences in replacement graphs."""

from array import array
from collections import deque


def site_pairs(table, candidates, *, boundary_masks=None):
    """Propagate principals from both sides of each possible interaction.

    Treat each position in a replacement as a site, shared across invocations
    of that rule. Its auxiliary ports can reach the corresponding boundary
    only if the principal at this site could meet that rule's partner.
    """
    tags = table["symbols"]
    arity = [tag["arity"] for tag in tags]
    rules = {tuple(r["pair"]): r for r in table["rules"] if tuple(r["pair"]) in candidates}
    assert len(rules) == len(candidates)
    bits = [1 << i for i in range(len(tags))]
    partners = [0] * len(tags)
    for p, n in rules:
        partners[p] |= bits[n]
        partners[n] |= bits[p]

    # Even vertices send, odd vertices receive. Store each adjacency list
    # as a chain of integer indices and share repeated sets of principals.
    head, target, link = array("i"), array("i"), array("i")
    seen, queued, pending = [], bytearray(), deque()
    shared, symbol, waiting, boundaries = {}, {}, {}, {}

    def allocate(ports):
        start = len(seen)
        seen.extend([0] * (2 * ports))
        queued.extend(bytes(2 * ports))
        head.extend([-1] * (2 * ports))
        return start

    def visit(x, labels):
        if not labels or not labels & ~seen[x]:
            return
        if seen[x]:
            labels |= seen[x]
            if len(shared) < 30000:
                labels = shared.setdefault(labels, labels)
        seen[x] = labels
        if not queued[x]:
            queued[x] = 1
            pending.append(x)

    def edge(x, y):
        link.append(head[x])
        head[x] = len(target)
        target.append(y)
        visit(y, seen[x])

    def wire(x, y):
        edge(x, y ^ 1)
        edge(y, x ^ 1)

    def agent(s):
        base = allocate(1 + arity[s])
        symbol[base + 1] = s
        waiting[base + 1] = partners[s]
        visit(base, bits[s])
        return base

    def install(row):
        nodes = [agent(s) for s in row["agents"]]
        boundary = allocate(sum(arity[s] for s in row["pair"]))

        def port(i, k):
            return (boundary if i < 0 else nodes[i]) + 2 * k

        for a, b in row["wires"]:
            wire(port(*a), port(*b))
        return boundary

    # Every digit can be followed by either digit or the end marker.
    reader = table["input"]
    digits = [agent(s) for s in reader["digits"]]
    heads = digits + [agent(reader["end"])]
    controller = reader["controller"]
    nodes = [agent(s) for s in controller["agents"]]
    for first in heads:
        for digit in digits:
            wire(first, digit + 2)
    for a, b in controller["wires"]:
        if [-1, 0] in (a, b):
            continue
        if b[0] < 0:
            a, b = b, a
        start = nodes[b[0]] + 2 * b[1]
        if a == [-1, 1]:
            for first in heads:
                wire(first, start)
        else:
            wire(nodes[a[0]] + 2 * a[1], start)

    while pending:
        x = pending.popleft()
        queued[x] = 0
        if x in waiting:
            hits = seen[x] & waiting[x]
            waiting[x] ^= hits
            s = symbol[x]
            while hits:
                t = (hits & -hits).bit_length() - 1
                hits &= hits - 1
                positive = tags[s]["positive"]
                pair = (s, t) if positive else (t, s)
                if pair not in boundaries:
                    boundaries[pair] = install(rules[pair])
                # Replace only the endpoint belonging to this site.
                # Boundary directions are reversed on the two sides.
                base = boundaries[pair] + (0 if positive else 2 * arity[t])
                for k in range(arity[s]):
                    wire(x + 2 + 2 * k, base + 2 * k + 1)
        i = head[x]
        while i >= 0:
            visit(target[i], seen[x])
            i = link[i]
    print(f"Site analysis retained {len(boundaries)} of {len(rules)} candidate pairs")
    if boundary_masks is not None:
        # Keep the sending side of each boundary port, in original port order.
        for pair, base in boundaries.items():
            size = sum(arity[i] for i in pair)
            boundary_masks[pair] = tuple(seen[base + 2*k] for k in range(size))
    return set(boundaries)
