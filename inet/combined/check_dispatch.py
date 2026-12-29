"""Recover the classification from the wiring and verify every local reaction."""

from collections import Counter


def edges(row):
    return Counter(tuple(sorted((tuple(a), tuple(b)))) for a, b in row["wires"])


def check_dispatch(source, target, classes):
    assert source["input"] == target["input"] and source["output"] == target["output"]
    tags, labels = source["symbols"], target["symbols"]
    assert labels[:len(tags)] == tags
    rules = {tuple(row["pair"]): row for row in target["rules"]}
    assert len(rules) == len(target["rules"])
    groups = {n: i for i, group in enumerate(classes) for n in group}
    assert all(not tags[x]["positive"] for x in groups)
    observed, covered = {}, set()

    def compare(original, key):
        """Remove the classifier wrappers and recover the original graph."""
        row = rules[key]
        covered.add(key)
        count = len(original["agents"])
        assert row["agents"][:count] == original["agents"]
        hidden = set(range(count, len(row["agents"])))
        wires = edges(row)
        projected = {}
        for i, symbol in enumerate(original["agents"]):
            if symbol not in groups:
                continue
            # The classifier's only auxiliary must face this principal.
            j, = [j for j in hidden if wires[(i, 0), (j, 1)] == 1]
            hidden.remove(j)
            host = row["agents"][j]
            assert host >= len(tags) and labels[host] == dict(positive=False, arity=1)
            assert observed.setdefault(symbol, host) == host
            del wires[(i, 0), (j, 1)]
            projected[j] = i
        assert not hidden

        def erase(i, k):
            if i not in projected:
                return i, k
            assert k == 0
            return projected[i], 0

        restored = Counter(tuple(sorted((erase(*a), erase(*b)))) for a, b in wires.elements())
        assert restored == edges(original)

    # Infer a wrapper for each group from one-step producers first.
    direct = routed = 0
    for row in source["rules"]:
        p, n = row["pair"]
        if n not in groups:
            compare(row, (p, n))
            direct += 1
    which = {groups[n]: host for n, host in observed.items()}
    for i, group in enumerate(classes):
        if i not in which:
            raise ValueError(f"No producer outside dispatch for group {i}")
        for n in group:
            assert observed.setdefault(n, which[i]) == which[i]

    # Check that the first reaction preserves all fields of the partner
    # and that the second gives exactly the original replacement.
    for row in source["rules"]:
        p, n = row["pair"]
        if n not in groups:
            continue
        first = p, observed[n]
        covered.add(first)
        code, = rules[first]["agents"]
        assert code >= len(tags) and labels[code] == tags[p]
        k = tags[p]["arity"]
        expected = Counter([((-1, k), (0, 0))] + [((-1, i), (0, i + 1)) for i in range(k)])
        assert edges(rules[first]) == expected
        compare(row, (code, n))
        routed += 1

    assert covered == set(rules)
    assert (direct, routed) == (8609, 2107)
    print(f"Matched {direct} one-step and {routed} two-step interactions against original rules")
