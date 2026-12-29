"""Limit wires per rewrite by sharing subgraphs behind an active pair."""

from collections import defaultdict
from itertools import combinations

from combine import interface
from replay import canonical, expand, step
from verify import check_table

LIMIT = 19
HOST = 4


def split(row, chosen):
    """Keep the original order of the selected agents and number the cut ports."""
    local = {j: i for i, j in enumerate(chosen)}
    inner, outside, cut = [], [], {}
    for u, v in row["wires"]:
        if u[0] not in local:
            u, v = v, u
        if u[0] not in local:
            outside.append([v, u])
            continue
        a = local[u[0]], u[1]
        if v[0] in local:
            inner.append(tuple(sorted((a, (local[v[0]], v[1])))))
        else:
            cut[a] = v
    key = tuple(row["agents"][i] for i in chosen), tuple(sorted(inner))
    return key, outside, cut


def defer(row, chosen, pair, order, tags):
    """Replace the selected part by two agents connected at their principals."""
    _, outside, cut = split(row, chosen)
    keep = [i for i in range(len(row["agents"])) if i not in chosen]
    nodes = [row["agents"][i] for i in keep]
    ids = {i: k for k, i in enumerate(keep)}
    ids[-1] = -1

    def port(endpoint):
        i, p = endpoint
        return [ids[i], p]

    wires = [[port(a), port(b)] for a, b in outside]
    pos = len(nodes)
    wires.append([[pos, 0], [pos + 1, 0]])
    n = tags[pair[0]]["arity"]
    for k, endpoint in enumerate(order):
        output = [pos, k + 1] if k < n else [pos + 1, k - n + 1]
        wires.append([port(cut[endpoint]), output])
    return dict(pair=row["pair"], agents=nodes + pair, wires=wires)


def factor(table, unused):
    """Prefer a rule that already builds the needed graph, then maximize reuse."""
    tags = table["symbols"].copy()
    fresh = len(tags)
    tags.append(dict(positive=True, arity=HOST))
    codes = defaultdict(list)
    public = interface(table)
    for i, t in enumerate(tags):
        if not t["positive"] and i not in public:
            codes[t["arity"]].append(i)
    rules = table["rules"]
    ready, choices = {}, defaultdict(dict)
    todo, plan = set(), {}
    for j, row in enumerate(rules):
        if len(row["wires"]) > LIMIT:
            todo.add(j)
            continue
        if tuple(row["pair"]) in unused:
            continue
        key, outside, cut = split(row, range(len(row["agents"])))
        if not outside:
            # Number exposed ports as the existing pair expects them.
            ready.setdefault(key, (row["pair"], sorted(cut, key=lambda x: cut[x][1])))

    for j in sorted(todo):
        row = rules[j]
        n = len(row["agents"])
        # Leave at most six agents alongside the two halves of the cut.
        for k in range(max(1, n - 6), n + 1):
            for selected in combinations(range(n), k):
                key, outside, cut = split(row, selected)
                width = len(cut)
                # The cut is wired twice. The first step also joins the pair.
                if max(len(outside) + 1 + width, len(key[1]) + width) > LIMIT:
                    continue
                if key in ready or HOST < width <= HOST + 8:
                    choices[key][j] = (selected, width)

    def score(key):
        hits = todo.intersection(choices[key])
        width = next(iter(choices[key].values()))[1]
        return bool(hits), key in ready, len(hits), -width, -len(key[0])

    added = []
    while todo:
        best = max(choices, key=score)
        hits = sorted(todo.intersection(choices[best]))
        assert hits
        if best not in ready:
            chosen, width = choices[best][hits[0]]
            key, _, cut = split(rules[hits[0]], chosen)
            order = sorted(cut)
            pair = [fresh, codes[width - HOST].pop(0)]
            ready[best] = pair, order
            wires = [[list(a), list(b)] for a, b in key[1]]
            wires.extend([[list(port), [-1, k]] for k, port in enumerate(order)])
            added.append(dict(pair=pair, agents=list(key[0]), wires=wires))
        for j in hits:
            plan[j] = defer(rules[j], choices[best][j][0], *ready[best], tags)
        todo.difference_update(hits)
    rows = [plan.get(j, row) for j, row in enumerate(rules)] + added
    return dict(table, symbols=tags, rule_count=len(rows), rules=sorted(rows, key=lambda r: r["pair"]))


def replay_all(original, target):
    """Contract each inserted pair once and recover the original open graph."""
    check_table(target)
    assert original["input"] == target["input"] and original["output"] == target["output"]
    assert original["symbols"] == target["symbols"][:len(original["symbols"])]
    arity = [t["arity"] for t in target["symbols"]]
    rules = {tuple(r["pair"]): r for r in target["rules"]}
    seen, changed = set(), set()
    for r in original["rules"]:
        key = tuple(r["pair"])
        row = rules[key]
        seen.add(key)
        if row == r:
            continue
        changed.add(key)
        state = expand(row["agents"], row["wires"], {})
        expected = canonical(expand(r["agents"], r["wires"], {}), arity)
        i, j = len(row["agents"]) - 2, len(row["agents"]) - 1
        assert ((i, 0), (j, 0)) in state[1]
        pair = state[0][i], state[0][j]
        seen.add(pair)
        actual = step(state, i, j, rules[pair], arity)
        assert canonical(actual, arity) == expected
    assert set(rules) == seen
    assert all(len(r["wires"]) <= LIMIT for r in rules.values())
    print(len(changed), "cuts replayed,", len(rules) - len(original["rules"]), "new rules")
    return changed
