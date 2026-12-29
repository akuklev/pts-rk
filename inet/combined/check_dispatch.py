"""Recover the classification from the wiring and verify every local reaction."""

from collections import Counter

from replay import canonical, expand, step


def edges(row):
    return Counter(tuple(sorted((tuple(a), tuple(b)))) for a, b in row["wires"])


def check_expansions(table, rows, paths):
    """Compare direct macro reactions with a classifier exposing one digit.

    Expand unary spellings on both sides. A specialized reaction can have
    already performed internal work. Find a common graph using only defined
    interactions, preserving every external wire and any blocked pair.
    """
    tags = table["symbols"]
    arity = [tag["arity"] for tag in tags]
    rules = {tuple(r["pair"]): r for r in table["rules"]}

    def reduce(agents, wires):
        state = expand(agents, wires, paths)
        for _ in range(128):
            nodes, edges = state
            for (i, p), (j, q) in edges:
                if min(i, j) < 0 or p or q:
                    continue
                if not tags[nodes[i]]["positive"]:
                    i, j = j, i
                row = rules.get((nodes[i], nodes[j]))
                if row is None:
                    continue
                labels, links = expand(row["agents"], row["wires"], paths)
                plain = dict(agents=[labels[k] for k in range(len(labels))], wires=links)
                state = step(state, i, j, plain, arity)
                break
            else:
                return canonical(state, arity)
        raise AssertionError("macro comparison budget")

    for row in rows:
        p, n = row["pair"]
        boundary = [((0, 0), (1, 0)), ((0, 1), (-1, 0))]
        boundary.extend(((1, i), (-1, i)) for i in range(1, arity[n] + 1))
        assert reduce([p, n], boundary) == reduce(row["agents"], row["wires"]), (p, n)


def check_dispatch(source, target, classes, triples, paths):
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
    original = {tuple(row["pair"]) for row in source["rules"]}
    direct = routed = 0
    expanded = []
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
        if p in triples:
            letter = triples[p]
            single = rules[letter, observed[n]]
            code, = single["agents"]
            assert rules[first]["agents"] == [code, letter, letter]
            assert edges(rules[first]) == Counter([
                ((-1, 1), (0, 0)), ((0, 1), (1, 0)), ((1, 1), (2, 0)), ((-1, 0), (2, 1)),
            ])
            assert (letter, n) in original
            expanded.append(row)
            continue
        code, = rules[first]["agents"]
        assert code >= len(tags) and labels[code] == tags[p]
        k = tags[p]["arity"]
        expected = Counter([((-1, k), (0, 0))] + [((-1, i), (0, i + 1)) for i in range(k)])
        assert edges(rules[first]) == expected
        compare(row, (code, n))
        routed += 1

    assert covered == set(rules)
    check_expansions(source, expanded, paths)
    assert (direct, routed, len(expanded)) == (7033, 3802, 287)
    assert direct + routed + len(expanded) == len(source["rules"])
    print("Classifier reactions (direct, coded, expanded)", direct, routed, len(expanded))
    return observed


def unused_pairs(classified, hosts, active, classes):
    """Project site analysis through the independently recovered classifier.

    Each active source pair uses either a direct interaction or a classifier
    followed by the corresponding coded interaction. For a packed triple
    the first output of the classifier is the code of its leading digit.
    Compute the difference after sharing, since distinct pairs can coincide.
    """
    rules = {tuple(row["pair"]): row for row in classified["rules"]}
    live = set()
    for p, n in active:
        if n in hosts:
            first = (p, hosts[n])
            live.add(first)
            p = rules[first]["agents"][0]
        live.add((p, n))
    assert live <= rules.keys()

    def project(pairs):
        return {(classes[p], classes[n]) for p, n in pairs}

    return project(rules) - project(live)
