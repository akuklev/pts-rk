"""Replay each grouped reaction on an open graph with numbered external ports."""

from collections import Counter

from replay import canonical, step


def check_narrow(source, target):
    for field in ("format", "machine", "width_multiplier", "input", "output"):
        assert source[field] == target[field]
    rules = {tuple(r["pair"]): r for r in target["rules"]}
    assert len(rules) == target["rule_count"] == 9980
    before = [t["arity"] for t in source["symbols"]]
    after = [t["arity"] for t in target["symbols"]]
    assert len(before) == 604 and len(after) == 607
    assert max(after) == max(len(r["agents"]) for r in rules.values()) == 8
    for i, a in enumerate(before):
        assert source["symbols"][i]["positive"] == target["symbols"][i]["positive"]
        assert after[i] == (a if a <= 8 else a - 7)
    carrier = len(before)
    assert after[carrier:] == [8, 0, 1]
    assert all(t["positive"] for t in target["symbols"][carrier:])

    def expand(labels, edges):
        # Number from the last auxiliary backwards, independently of the
        # generator's forward assignment of carrier slots.
        nodes = dict(enumerate(labels))
        links, moved = [], {}
        for i, label in enumerate(labels):
            if before[label] > 8:
                j = len(nodes)
                nodes[j] = carrier
                links.append(((i, after[label]), (j, 0)))
                for k in range(8):
                    moved[i, before[label] - k] = (j, 8 - k)
        for u, v in edges:
            a, b = tuple(u), tuple(v)
            links.append((moved.get(a, a), moved.get(b, b)))
        return nodes, links

    counts = Counter()
    seen = set()
    for row in source["rules"]:
        x, y = row["pair"]
        boundary = [(i, k + 1) for i, t in enumerate((x, y)) for k in range(before[t])]
        edges = [((0, 0), (1, 0))] + [(p, (-1, k)) for k, p in enumerate(boundary)]
        state = expand([x, y], edges)
        goal = canonical(expand(row["agents"], row["wires"]), after)
        seen.add((x, y))
        state = step(state, 0, 1, rules[x, y], after)

        # Only the carrier and the two triggers may take further steps.
        # Leave every ordinary active pair in the replacement untouched.
        length = 1
        while True:
            nodes, wires = state
            contacts = []
            for (i, p), (j, q) in wires:
                if min(i, j) < 0 or p or q:
                    continue
                if nodes[j] >= carrier:
                    i, j = j, i
                if nodes[i] >= carrier:
                    contacts.append((i, j))
            if not contacts:
                break
            assert len(contacts) == 1 and length < 3
            i, j = contacts[0]
            key = nodes[i], nodes[j]
            seen.add(key)
            state = step(state, i, j, rules[key], after)
            length += 1
        assert canonical(state, after) == goal, (x, y)
        counts[length] += 1
    assert seen == set(rules)
    assert sum(a > 8 for a in before) == 17
    assert sum(max(before[x], before[y]) > 8 for x, y in seen if x < carrier) == 88
    assert counts == {1: 9663, 2: 132, 3: 27}
    print(f"Replayed {sum(counts.values())} open graphs covering {len(seen)} rules", counts)
