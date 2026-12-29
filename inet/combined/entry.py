"""Compile the reader's initial contact with a bit or the end marker."""

from replay import canonical, expand, step


def enter(table):
    reader = table["input"]
    start = reader["controller"]
    rules = {tuple(r["pair"]): r for r in table["rules"]}
    arities = [t["arity"] for t in table["symbols"]]
    entry = len(arities)
    tags = table["symbols"] + [dict(positive=False, arity=1)]
    rows = table["rules"].copy()
    for label in reader["digits"] + [reader["end"]]:
        # In a digit reaction the unseen tail is boundary slot 0, then
        # the controller's result is slot 1. End exposes only the result.
        end = label == reader["end"]
        nodes = dict(enumerate(start["agents"] + [label]))
        first = len(nodes) - 1

        def slot(i, k):
            if i >= 0:
                return i, k
            return (first, 0) if k else (-1, arities[label])

        edges = [(slot(*x), slot(*y)) for x, y in start["wires"]]
        if not end:
            edges.append(((first, 1), (-1, 0)))

        count = 0
        while True:
            pair = next(((i, j) for (i, p), (j, q) in edges
                         if min(i, j) >= 0 and not p and not q), None)
            if pair is None:
                break
            assert count < 41
            i, j = pair
            if not tags[nodes[i]]["positive"]:
                i, j = j, i
            rule = rules[nodes[i], nodes[j]]
            nodes, edges = step((nodes, edges), i, j, rule, arities)
            count += 1

        if end:
            reject = table["output"]["reject"]
            goal = expand(reject["agents"], reject["wires"], {})
            assert canonical((nodes, edges), arities) == canonical(goal, arities)
            assert count == 41
        else:
            assert count == 1 and len(nodes) == 7
        ids = {old: i for i, old in enumerate(nodes)}
        ids[-1] = -1
        wires = [[[ids[i], p], [ids[j], q]] for (i, p), (j, q) in edges]
        agents = list(nodes.values())
        assert len(agents) <= 8
        assert canonical(expand(agents, wires, {}), arities) == canonical((nodes, edges), arities)
        rows.append(dict(pair=[label, entry], agents=agents, wires=wires))
        print(f"Entry {label}, internal steps {count}, output agents {len(agents)}")

    controller = dict(agents=[entry], wires=[[[0, 0], [-1, 1]], [[0, 1], [-1, 0]]])
    return dict(table, symbols=tags, input=dict(reader, controller=controller),
                rules=sorted(rows, key=lambda row: row["pair"]), rule_count=len(rows))
