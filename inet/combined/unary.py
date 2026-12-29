"""Compile bounded paths of unary agents and precompute internal interactions."""


def blocks(table):
    # IDs in the checked quotient. Recognize runs of five, plus the partially
    # filled stacks of one to four returns after a copy or traversal control.
    patterns = [(63,) * 5]
    for head, frame in [(169, 431), (266, 432), (232, 563), (562, 564), (562, 637)]:
        patterns.append((frame,) * 5)
        for k in range(4, 0, -1):
            patterns.append((head,) + (frame,) * k)
    return dict(enumerate(patterns, len(table["symbols"])))


def contract(row, left, right, replacement, arity):
    """Plug in a replacement by forwarding the peers of consumed auxiliary ports."""
    old = row["agents"]
    agents = old + replacement["agents"]
    split = arity[old[left]]
    peer = {}
    for x, y in row["wires"]:
        peer[tuple(x)] = tuple(y)
        peer[tuple(y)] = tuple(x)

    def port(endpoint):
        i, p = endpoint
        if i >= 0:
            return len(old) + i, p
        return peer[(left, p + 1) if p < split else (right, p - split + 1)]

    for edge in replacement["wires"]:
        a, b = map(port, edge)
        assert a != b
        peer[a], peer[b] = b, a

    keep = [k for k in range(len(agents)) if k not in (left, right)]
    index = {x: j for j, x in enumerate(keep)}
    index[-1] = -1
    wires = [
        [[index[i], p], [index[j], q]]
        for (i, p), (j, q) in peer.items()
        if i in index and j in index and (i, p) < (j, q)
    ]
    return dict(pair=row["pair"], agents=[agents[k] for k in keep], wires=wires)


def reduce_internal(row, rules, tags, arity):
    """Only contract principal pairs wholly inside this graph."""
    for _ in range(128):
        agents = row["agents"]
        for (i, p), (j, q) in row["wires"]:
            if min(i, j) < 0 or p or q:
                continue
            if not tags[agents[i]]["positive"]:
                i, j = j, i
            replacement = rules.get((agents[i], agents[j]))
            if replacement and len(agents) - 2 + len(replacement["agents"]) <= 15:
                row = contract(row, i, j, replacement, arity)
                break
        else:
            return row
    raise ValueError(f"internal reduction exceeded its limit for {row['pair']}")


def find_path(row, patterns):
    # A path goes from auxiliary port 1 to the next principal port.
    links = {}
    for a, b in row["wires"]:
        if min(a[0], b[0]) < 0:
            continue
        if b[1] == 1:
            a, b = b, a
        if a[1] == 1 and b[1] == 0:
            links[a[0]] = b[0]

    agents = row["agents"]
    for symbol, pattern in patterns:
        for i, label in enumerate(agents):
            if label != pattern[0]:
                continue
            path = [i]
            for x in pattern[1:]:
                j = links.get(path[-1])
                if j is None or j in path or agents[j] != x:
                    break
                path.append(j)
            else:
                return symbol, path
    return None


def fold(row, patterns):
    """Contract a path, keeping its first principal and last auxiliary port."""
    while match := find_path(row, patterns):
        symbol, path = match
        hidden = {(i, 1) for i in path[:-1]} | {(i, 0) for i in path[1:]}
        keep = [i for i in range(len(row["agents"])) if i not in path[1:]]
        index = {x: j for j, x in enumerate(keep)}
        index[-1] = -1
        index[path[-1]] = index[path[0]]
        agents = [symbol if x == path[0] else row["agents"][x] for x in keep]
        wires = []
        for x, y in row["wires"]:
            assert (tuple(x) in hidden) == (tuple(y) in hidden)
            if tuple(x) not in hidden:
                wires.append([[index[i], p] for i, p in (x, y)])
        row = dict(pair=row["pair"], agents=agents, wires=wires)
    return row


def specialize(table, extra):
    """Supply every original interaction for every spelling of its two heads."""
    tags = table["symbols"].copy()
    arity = [tag["arity"] for tag in tags]
    rules = {tuple(r["pair"]): r for r in table["rules"]}
    cases = {i: [i] for i in range(len(tags))}
    for symbol, path in extra.items():
        assert symbol == len(tags) and all(arity[x] == 1 for x in path)
        tags.append(tags[path[0]])
        cases[path[0]].append(symbol)
    patterns = sorted(extra.items(), key=lambda item: -len(item[1]))

    def lift(rule, x, y):
        # The old RHS already consumes both heads. Attach the unconsumed
        # tails of either input between that RHS and its boundary.
        agents = rule["agents"].copy()
        substitute, tail = {}, []
        for symbol, offset in [(x, 0), (y, arity[rule["pair"][0]])]:
            if symbol not in extra:
                continue
            start = len(agents)
            agents.extend(extra[symbol][1:])
            substitute[offset] = [start, 0]
            for i in range(start, len(agents) - 1):
                tail.append([[i, 1], [i + 1, 0]])
            tail.append([[len(agents) - 1, 1], [-1, offset]])

        def rename(z):
            return substitute.get(z[1], z) if z[0] < 0 else z

        edges = [[rename(a), rename(b)] for a, b in rule["wires"]]
        row = dict(pair=[x, y], agents=agents, wires=edges + tail)
        return fold(reduce_internal(row, rules, tags, arity), patterns)

    rows = [lift(r, x, y) for (a, b), r in rules.items() for x in cases[a] for y in cases[b]]
    rows.sort(key=lambda r: r["pair"])
    return dict(table, symbols=tags, rules=rows, rule_count=len(rows))
