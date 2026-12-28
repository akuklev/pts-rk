"""Exercise every exit of the prefix switch on open graphs."""

from replay import canonical, step


def graph(left, right):
    """Terms use integer leaves for arbitrary uninspected subgraphs."""
    nodes, edges = {}, []

    def build(term, peer):
        if isinstance(term, int):
            edges.append((peer, (-1, term)))
            return
        i = len(nodes)
        nodes[i] = term[0]
        if peer is not None:
            edges.append((peer, (i, 0)))
        for k, child in enumerate(term[1:], 1):
            build(child, (i, k))

    build(left, None)
    build(right, (0, 0))
    return nodes, edges


def check_dispatch(tags, rules, mapping):
    """The first mismatch or premature end uniquely determines the control path."""
    arity = [tag["arity"] for tag in tags]
    end = (4489,)
    digits = (4488, 4486)
    out = (4490, (4491, 0))

    def test(words, tail, expected=None):
        def cells(xs):
            result = tail
            for word in reversed(xs):
                result = (4474, word, result)
            return result

        state = graph(end, (4476, cells(words), out))
        if expected is None:
            goal = graph(cells(words), (4471, end, out))
        else:
            tree_out = (mapping[3326], (mapping[4451], 0))
            goal = graph(cells(expected), (mapping[3302], end, tree_out))
        for count in range(21):
            if canonical(state, arity) == canonical(goal, arity):
                assert count <= 20 if expected is None else count == 20
                return
            nodes, edges = state
            (i, j), = [(i, j) for (i, p), (j, q) in edges if min(i, j) >= 0 and p == q == 0]
            if not tags[nodes[i]]["positive"]:
                i, j = j, i
            state = step(state, i, j, rules[nodes[i], nodes[j]], arity)
        raise ValueError(f"incorrect prefix switch for {words}")

    def bits(x, n, suffix):
        for i in reversed(range(n)):
            suffix = (digits[(x >> i) & 1], suffix)
        return suffix

    # Five short word lists. Then two tags × six positions × two ways
    # to fail, followed by one success. The suffixes are distinct open ports.
    for k in range(5):
        test(list(range(1, k + 1)), end)
    first, fifth = bits(57, 6, 1), bits(56, 6, 5)
    for i in range(6):
        for rest in (end, (digits[1 - ((57 >> i) & 1)], 1)):
            test([bits(57, i, rest), 2, 3, 4, 5], 6)
        for rest in (end, (digits[1 - ((56 >> i) & 1)], 5)):
            test([first, 2, 3, 4, bits(56, i, rest)], 6)
    test([first, 2, 3, 4, fifth], 6, [bits(48, 6, 1), 2, 3, 4, bits(40, 6, 5)])
    print("Checked all 30 prefix-switch exits on open graphs")
