"""Compare the five ways to route each join with the ordinary two-step join."""

from itertools import product

from replay import canonical, expand, step


def check_joins(table):
    rules = {tuple(row["pair"]): row for row in table["rules"]}
    arity = [tag["arity"] for tag in table["symbols"]]

    def ordinary(x, y, control):
        # The boundary exposes the right payload, the left and the result.
        j, k = arity[y], arity[x]
        nodes = {0: x, 1: y, 2: control}
        wires = [((0, 0), (2, 0)), ((2, 1), (1, 0)), ((2, 2), (-1, k + j))]
        wires += [((1, i + 1), (-1, i)) for i in range(j)]
        wires += [((0, i + 1), (-1, j + i)) for i in range(k)]
        state = nodes, wires
        for _ in range(2):
            nodes, wires = state
            (a, b), = [(i, j) for (i, p), (j, q) in wires if min(i, j) >= 0 and p == q == 0]
            if not table["symbols"][nodes[a]]["positive"]:
                a, b = b, a
            state = step(state, a, b, rules[nodes[a], nodes[b]], arity)
        return state

    def routed(state, mode, extra, marker):
        if mode is None:
            return state
        nodes, edges = state
        nodes = nodes.copy()
        # Insert the extra wire after the right payload, shifting later slots.
        size = sum(i == -1 for edge in edges for i, _ in edge)

        def remap(i, k):
            return i, k + int(i == -1 and k >= extra)

        wires = [(remap(*a), remap(*b)) for a, b in edges]
        (root, port), = [p for edge in wires if (-1, size) in edge for p in edge if p[0] != -1]
        assert port == 0
        count = arity[nodes[root]]
        nodes[root] = marker(mode, nodes[root])
        assert arity[nodes[root]] == count + 1
        wires.append(((root, count + 1), (-1, extra)))
        return nodes, wires

    def audit(start, alphabet, control):
        def marker(q, x):
            return start + q + 4 * alphabet.index(x)

        for x, y in product(alphabet, repeat=2):
            baseline = ordinary(x, y, control)
            for q in (None, 0, 1, 2, 3):
                key = (y, marker(0, x)) if q is None else (marker(2 + q % 2, y), marker(q // 2, x))
                row = rules[key]
                expected = routed(baseline, q, arity[y], marker)
                actual = expand(row["agents"], row["wires"], {})
                assert canonical(expected, arity) == canonical(actual, arity), key
        print(f"Verified {5 * len(alphabet)**2} packet rewrites against two-step join {control}")

    audit(807, [41, 42, 20, 64], 290)
    audit(831, [41, 42, 71], 271)
