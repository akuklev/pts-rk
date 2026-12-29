"""Apply a fixed relabelling and replay every replacement, preserving boundary order."""
import json
from pathlib import Path

from combine import rename
from replay import canonical, expand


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
