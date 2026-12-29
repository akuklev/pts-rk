"""Compare complete open-port graphs before specialization, including disconnected components."""

from itertools import product

from replay import canonical, step
from pipeline import ENTRIES


def net(pattern):
    """Use integers for open ports and tuples for agents with auxiliary wires."""
    nodes, wires = {}, []

    def make(term):
        if isinstance(term, int):
            return (-1, term)
        tag, *args = term
        i = len(nodes)
        nodes[i] = tag
        for p, arg in enumerate(args, 1):
            wires.append(((i, p), make(arg)))
        return (i, 0)
    wires.append(tuple(make(x) for x in pattern))
    return nodes, wires


def reducer(table):
    rows = {tuple(x["pair"]): x for x in table["rules"]}
    arity = [s["arity"] for s in table["symbols"]]

    def reduce(state):
        for _ in range(1000):
            nodes, edges = state
            for (i, p), (j, q) in edges:
                if i >= 0 and j >= 0 and not p and not q:
                    if not table["symbols"][nodes[i]]["positive"]:
                        i, j = j, i
                    state = step(state, i, j, rows[nodes[i], nodes[j]], arity)
                    break
            else:
                return canonical(state, arity)
        raise AssertionError("interaction budget")
    return reduce


def word(bits, zero):
    ans = (zero + 1,)
    for bit in reversed(bits):
        ans = (zero - bit, ans)
    return ans


def check_pipeline(before, after):
    reference, transformed = map(reducer, (before, after))

    def compare(*args):
        graph = net(args)
        assert reference(graph) == transformed(graph), args

    copies = tries = 0
    for length in range(1, 7):
        for bits in product(range(2), repeat=length):
            for i, control in enumerate(ENTRIES):
                compare(word(bits, 96 if i < 8 else 63), (control, 0))
                copies += 1
            if length > 4:
                continue
            # Expose every untouched sibling as a distinct boundary.
            for depth in range(1, length + 1):
                for tip in [(57,)] + ([(71, length + 2)] if depth == length else []):
                    root = tip
                    for i in reversed(range(depth)):
                        sibling = 2 + i
                        root = (21, sibling, root) if bits[i] else (21, root, sibling)
                    for tag in (225, 248, 271):
                        ctrl = (tag, word(bits, 63), 1, 0)
                        if tag == 271:
                            ctrl = (tag, word(bits, 63), 0)
                        if tag == 248:
                            ctrl = (tag, word(bits, 63), word(bits[::-1], 63), 0)
                        compare(root, ctrl)
                        tries += 1
    assert (copies, tries) == (1386, 384)
    print(copies, "word graphs and", tries, "trie graphs matched")
