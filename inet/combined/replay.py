"""Replay each specialized rule using the preceding table and a separate graph reducer."""

from collections import Counter, defaultdict


def expand(agents, wires, extra):
    """Expand unary blocks without changing either external endpoint."""
    nodes, edges, last = {}, [], {}
    fresh = len(agents)
    for i, symbol in enumerate(agents):
        path = extra.get(symbol, (symbol,))
        nodes[i] = path[0]
        prev = i
        for label in path[1:]:
            nodes[fresh] = label
            edges.append(((prev, 1), (fresh, 0)))
            prev = fresh
            fresh += 1
        last[i] = prev

    def port(endpoint):
        i, p = endpoint
        return (last[i] if i >= 0 and p else i), p

    edges.extend((port(x), port(y)) for x, y in wires)
    return nodes, edges


def step(state, i, j, rule, arity):
    nodes, edges = state
    boundary = [(a, b) for a in (i, j) for b in range(1, arity[nodes[a]] + 1)]
    offset = max(nodes) + 1
    agents = {k: t for k, t in nodes.items() if k not in (i, j)}
    agents.update({k + offset: t for k, t in enumerate(rule["agents"])})

    def port(z):
        k, p = z
        return boundary[p] if k < 0 else (k + offset, p)

    # At first each old auxiliary has degree two. Splice it out, including
    # chains where the two consumed agents were connected at other ports.
    links = defaultdict(list)
    for x, y in edges + [(port(u), port(v)) for u, v in rule["wires"]]:
        if (i, 0) in (x, y):
            assert (j, 0) in (x, y)
            continue
        links[x].append(y)
        links[y].append(x)
    for x in boundary:
        u, v = links.pop(x)
        assert u != x and v != x and u != v
        links[u].remove(x)
        links[v].remove(x)
        links[u].append(v)
        links[v].append(u)
    return agents, [(x, y) for x, (y,) in links.items() if x < y]


def canonical(state, arity):
    """Keep the boundary fixed and compare port graphs up to internal numbering."""
    nodes, edges = state
    peer = dict(edges + [(v, u) for u, v in edges])
    assert len(peer) == 2 * len(edges)

    def component(root):
        order, number, result = [root], {root: 0}, []
        for k in order:
            neighbors = []
            ports = (sorted(p for i, p in peer if i == -1) if k == -1
                     else range(arity[nodes[k]] + 1))
            for p in ports:
                q, z = peer[k, p]
                if q not in number:
                    number[q] = len(order)
                    order.append(q)
                neighbors.append((number[q], z))
            result.append((nodes.get(k, -1), neighbors))
        return result, set(order)

    rooted, used = component(-1)
    free, detached = set(nodes) - used, []
    while free:
        _, current = component(next(iter(free)))
        detached.append(min(component(i)[0] for i in current))
        free -= current
    return rooted, sorted(detached)


def replay(source, target, extra):
    for field in ("format", "machine", "width_multiplier", "input", "output"):
        assert source[field] == target[field]
    tags = source["symbols"]
    arity = [t["arity"] for t in tags]
    assert target["symbols"][:len(tags)] == tags
    assert set(extra) == set(range(len(tags), len(target["symbols"])))
    heads = {i: [i] for i in range(len(tags))}
    for i, path in extra.items():
        assert len(path) > 1 and all(arity[x] == 1 for x in path)
        assert target["symbols"][i] == tags[path[0]]
        heads[path[0]].append(i)
    rules = {tuple(r["pair"]): r for r in source["rules"]}
    expected = {(x, y) for a, b in rules for x in heads[a] for y in heads[b]}
    assert expected == {tuple(r["pair"]) for r in target["rules"]}
    assert len(expected) == len(target["rules"])

    def find(state, goal, count):
        if canonical(state, arity) == goal:
            return count
        if count == 128:
            return None
        nodes, edges = state
        for (i, p), (j, q) in edges:
            if min(i, j) < 0 or p or q:
                continue
            if not tags[nodes[i]]["positive"]:
                i, j = j, i
            rule = rules.get((nodes[i], nodes[j]))
            if rule:
                length = find(step(state, i, j, rule, arity), goal, count + 1)
                if length:
                    return length
        return None

    lengths = Counter()
    for row in target["rules"]:
        pair = row["pair"]
        boundary = [(i, p) for i, x in enumerate(pair)
                    for p in range(1, target["symbols"][x]["arity"] + 1)]
        wires = [((0, 0), (1, 0))] + [(p, (-1, k)) for k, p in enumerate(boundary)]
        start = expand(pair, wires, extra)
        goal = canonical(expand(row["agents"], row["wires"], extra), arity)
        first = rules[start[0][0], start[0][1]]
        count = find(step(start, 0, 1, first, arity), goal, 1)
        assert count, ("cannot replay", pair)
        lengths[count] += 1
    print(f"Replayed {sum(lengths.values())} rules in {min(lengths)} to "
          f"{max(lengths)} interactions each")
