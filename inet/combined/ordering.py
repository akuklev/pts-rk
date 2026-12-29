"""Apply a fixed relabelling and replay every replacement, preserving boundary order."""
from collections import Counter
import json
from pathlib import Path

from combine import interface, rename
from replay import canonical, expand


def share_private(table, base):
    """Reuse a symbol only when it has no interaction with any new partner."""
    tags = table["symbols"]
    partners = [set() for _ in tags]
    for row in table["rules"]:
        x, y = row["pair"]
        partners[x].add(y)
        partners[y].add(x)

    public = interface(table)
    labels = dict(enumerate(range(base)))
    for i in range(base, len(tags)):
        options = [j for j in range(base)
                   if j not in public and tags[j] == tags[i]
                   and partners[i].isdisjoint(partners[j])]
        assert options and i not in public, i
        # The index stores one bitmap per distinct negative domain.
        # Avoid splitting a shared domain and favor a result already in use.
        domains = Counter(frozenset(partners[j]) for j in range(base)
                          if not tags[j]["positive"])

        def cost(j):
            gain = 0
            if not tags[j]["positive"]:
                domain = frozenset(partners[j])
                gain = int(domains[domain] == 1) + int((domain | partners[i]) in domains)
            return -gain, len(partners[j]), j

        target = labels[i] = min(options, key=cost)
        for peer in partners[i]:
            partners[peer].remove(i)
            partners[peer].add(target)
        partners[target].update(partners[i])

    result = rename(table, labels, table["rules"])
    assert len(result["rules"]) == len(table["rules"])
    return result


def reorder(row, order):
    agents = row["agents"]
    assert sorted(order) == list(range(len(agents)))
    positions = {old: new for new, old in enumerate(order)}
    positions[-1] = -1
    wires = sorted(sorted([positions[i], p] for i, p in edge) for edge in row["wires"])
    return dict(row, agents=[agents[i] for i in order], wires=wires)


def order(table):
    """Choose a shared physical layout without changing any graph."""
    path = Path(__file__).with_name("ordering.json")
    witness = json.loads(path.read_text())
    labels = dict(enumerate(witness["labels"]))
    assert sorted(labels.values()) == list(range(len(table["symbols"])))
    inverse = {v: k for k, v in labels.items()}
    perms = {int(i): p for i, p in witness["agents"].items()}
    assert perms.keys() <= set(range(len(table["rules"])))
    changed = [reorder(r, perms.get(i, range(len(r["agents"]))))
               for i, r in enumerate(table["rules"])]
    result = rename(table, labels, changed)
    rows = {tuple(r["pair"]): r for r in result["rules"]}
    assert len(rows) == len(table["rules"])
    arity = [s["arity"] for s in table["symbols"]]
    for r in table["rules"]:
        t = rows[tuple(labels[i] for i in r["pair"])]
        a = expand(r["agents"], r["wires"], {})
        b = expand([inverse[j] for j in t["agents"]], t["wires"], {})
        assert canonical(a, arity) == canonical(b, arity)
    print("Fixed boundary graph checks", len(rows), "local permutations", len(perms))
    return result
