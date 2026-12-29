"""Audit the admission guards, classifier returns and open traversal graphs."""

from itertools import product

from flow import possible_pairs
from replay import canonical, expand, step
from sites import site_pairs
from traverse import STATES, unary_chain


# IDs in the trimmed union before sharing any symbols. Each row gives
# branch, leaf, pad, one, zero, end, return handler and entry pair.
TREES = (
    (1435, 1434, 1433, 1093, 1094, 1095, 6009, (1439, 6688)),
    (1103, 1102, 1099, 1100, 1101, 1098, 5307, (1104, 5309)),
    (582, 584, 591, 913, 914, 918, 3619, (585, 3645)),
)
# The two ungrouped alphabets for the concatenated words.
APPEND = (
    (853, 858, 865, (852, 4008), (850, 4005)),
    (1624, 1625, 1623, (1635, 6441), (1630, 6443)),
)
TARGET = {(38, 251), (68, 245), (16, 418), (17, 426), (17, 427)}


def ingress(union, names, boundary_masks=None):
    """Check all unmerged entries and recursively bound their field labels."""
    def project(labels):
        return tuple(names[i] for i in labels)

    rows = {tuple(r["pair"]): r["agents"] for r in union["rules"]}
    expected = {t[-1] for t in TREES} | {a for s in APPEND for a in s[-2:]}
    expected.update({(582, 2349), (1103, 5311)})
    assert {p for p in rows if project(p) in TARGET} == expected
    if boundary_masks is None:
        boundary_masks = {}
        site_pairs(union, possible_pairs(union), boundary_masks=boundary_masks)
    assert expected <= boundary_masks.keys()

    def bound(mask, members):
        assert mask and not mask & ~sum(1 << k for k in members), members

    def closed(agent, members):
        arity = union["symbols"][agent]["arity"]
        uses = [p for p in boundary_masks if p[0] == agent]
        assert arity > 0 and uses
        for p in uses:
            for i in range(arity):
                bound(boundary_masks[p][i], members)

    for branch, head, pad, one, zero, end, handler, start in TREES:
        raw = branch == 1435
        grammar = (16, 60, 56, 92, 93, 94) if raw else (16, 59, 56, 59, 60, 61)
        assert project((branch, head, pad, one, zero, end)) == grammar
        for d in (zero, one):
            closed(d, (zero, one, end))
        closed(branch, (branch, head))
        closed(head, (pad, one, zero))
        bound(boundary_masks[start][0], (branch, head))
        if not raw:
            eraser = (branch, 5311 if branch == 1103 else 2349)
            assert project(eraser) == (16, 418)
            for slot in (0, 1):
                bound(boundary_masks[eraser][slot], (branch, head))

        # In these three traversals 370 accepts exactly six answers.
        # Its grouped reaction with answer 39 belongs to another use.
        assert names[handler] == 370
        returns = [(names[x], project(row)) for (x, y), row in rows.items() if y == handler]
        assert sorted(returns) == sorted((x, (st, 369)) for x, st in STATES.items())
        traversals = [(names[y], row) for (a, y), row in rows.items()
                      if a == branch and names[y] in STATES.values()]
        assert sorted(t for t, _ in traversals) == sorted(STATES.values())
        assert all(row[1] == handler and project(row) == (st, 370) for st, row in traversals)
        print("Verified tree", branch, "leaf", head, "at", start, "and handler", handler)

    for one, zero, end, p, q in APPEND:
        assert project((one, zero, end)) == (59, 60, 61)
        for d in (one, zero):
            closed(d, (zero, one, end))
        for pair, slots, key in [(p, (3, 2), (17, 426)), (q, (0, 2), (17, 427))]:
            assert project(pair) == key
            for i in slots:
                bound(boundary_masks[pair][i], (one, zero, end))
            print("Verified append fields", slots, "at", pair)


def responses(table):
    """Close the classifier's possible return symbols under prepending a digit."""
    rules = {tuple(r["pair"]): r for r in table["rules"]}
    tags = table["symbols"]

    def result(a, b):
        # The result principal must be on the last boundary slot.
        row = rules[a, b]
        last = [-1, tags[a]["arity"] + tags[b]["arity"] - 1]
        [(i, k)] = [v for edge in row["wires"] for u, v in (edge, edge[::-1]) if u == last]
        assert i >= 0 and k == 0, (a, b, i, k)
        symbol = row["agents"][i]
        assert tags[symbol]["positive"]
        return symbol

    def respond(answers, frames):
        for frame in frames:
            answers = {result(a, frame) for a in answers}
        return answers

    for marker, digits, nil, states in [(59, (59, 60, 527), 61, (375, 530, 529)),
                                        (60, (92, 93, 534), 94, (375, 533, 532))]:
        replies = {s: {result(nil, s)} for s in states}
        while True:
            size = sum(map(len, replies.values()))
            for state in states:
                for digit in digits:
                    target, *frames = unary_chain(rules[digit, state], tags)
                    assert target in states
                    replies[state].update(respond(replies[target], frames))
            if sum(map(len, replies.values())) == size:
                break
        symbols = replies[375] | {result(56, 375)}
        for state in STATES.values():
            scan, *frames = unary_chain(rules[marker, state], tags)
            assert scan == 375
            outgoing = respond(symbols, frames)
            assert outgoing <= STATES.keys(), (marker, state, outgoing)
        print("All six classifier returns closed for", marker, len(symbols), "possible answer tags")


def _trees(leaves):
    """Enumerate all ordered full binary trees with the given leaves."""
    if len(leaves) == 1:
        yield leaves[0]
    for k in range(1, len(leaves)):
        for left in _trees(leaves[:k]):
            for right in _trees(leaves[k:]):
                yield (16, left, right)


def tests(original, target):
    """Compare replacements before reusing any of the new controls' labels."""
    tags = target["symbols"]
    arity = [t["arity"] for t in tags]
    old, new = [{tuple(r["pair"]): r for r in t["rules"]} for t in (original, target)]
    base = len(original["symbols"])
    assert tags[:base] == original["symbols"]
    assert {p for p in old if old[p] != new[p]} == TARGET
    assert all(y >= base for x, y in new.keys() - old.keys())
    # Recover the private controls in the allocation order of traverse.py.
    (_, _, first0, first1, walk, _, _, _, stage1, stage2, child) = range(base, len(tags))
    assert new[38, 251]["agents"][0] == first0 and new[68, 245]["agents"][0] == first1
    seen = set()

    def graph(*terms):
        # A whole test tree can exceed the replacement size limit.
        # Consecutive terms form an equation. Integers are external slots.
        labels, edges = [], []

        def root(term):
            if isinstance(term, int):
                assert term >= 0
                return -1, term
            i = len(labels)
            labels.append(term[0])
            assert len(term) - 1 == arity[term[0]]
            for port, arg in enumerate(term[1:], 1):
                edges.append(((i, port), root(arg)))
            return i, 0

        for a, b in zip(terms[::2], terms[1::2], strict=True):
            edges.append((root(a), root(b)))
        return expand(labels, edges, {})

    def norm(state, rules):
        for _ in range(1200):
            nodes, edges = state
            for (i, p), (j, q) in edges:
                if min(i, j) < 0 or p or q:
                    continue
                if not tags[nodes[i]]["positive"]:
                    i, j = j, i
                pair = nodes[i], nodes[j]
                if rules is new:
                    seen.add(pair)
                state = step(state, i, j, rules[pair], arity)
                break
            else:
                return canonical(state, arity)
        raise AssertionError("open graph did not finish")

    def agree(a, b):
        assert norm(a, old) == norm(b, new)

    def bits(seq, rest):
        for k in reversed(seq):
            rest = (k, rest)
        return rest

    # Hold the word tail and continuation open. Also check the data
    # wire of each incoming answer for the three noninitial visitors.
    for marker, state, first in [(60, 366, first0), (59, 367, first1)]:
        agree(graph((marker, 0), (state, 1)), graph((marker, 0), (first, 1)))
        for answer, ctrl in STATES.items():
            for visitor in (walk, stage1, stage2):
                agree(graph((marker, 0), (ctrl, 2), 1, 3),
                      graph((marker, 0), (visitor, (answer, 1), 3, 2)))
    print("Checked 38 leaf cases on open boundaries")

    def check_tree(tree, marker, state, first):
        agree(graph(tree, (state, 0)), graph(tree, (first, 0)))
        if marker == 59:
            example = graph(tree, (418, 0))
            agree(example, example)

    small = deep = erased = 0
    for marker, first, state, digits, end in [(60, first0, 366, (92, 93, 534), 94),
                                              (59, first1, 367, (59, 60, 527), 61)]:
        leaves = [(marker, (56,))] + [
            (marker, bits(seq, (end,))) for k in (1, 2) for seq in product(digits, repeat=k)
        ]
        for left, right in product(leaves, repeat=2):
            for tree in [(16, left, right), (16, (16, left, right), leaves[0]),
                         (16, leaves[0], (16, left, right))]:
                check_tree(tree, marker, state, first)
                small += 1

        # Exercise the unrestricted fork below both delayed levels.
        one, zero, triple = digits
        words = [(56,), (one, (end,)), (zero, (end,)), (triple, (one, (end,)))]
        for n in (5, 6):
            for offset in range(4):
                leaves = [(marker, words[(x + offset) % 4]) for x in range(n)]
                for tree in _trees(leaves):
                    check_tree(tree, marker, state, first)
                    deep += 1
                    erased += int(marker == 59)
    assert {(16, x) for x in (walk, stage1, stage2, 418, child)} <= seen
    assert (small, deep, erased) == (1014, 448, 224)
    print("Checked", small, "fork examples with open results")
    print("Deep traversal comparisons", deep, "erasure comparisons", erased)

    # Leave all unrelated fields and the final suffix open.
    cases = 0
    words = [seq for k in range(3) for seq in product((59, 60, 527), repeat=k)]
    for a, b in product(words, repeat=2):
        for kind in (426, 427):
            if kind == 426:
                example = graph((17, 0, 1), (426, bits(b, (61,)), bits(a, (61,)), 2, 3, 4, 5, 6))
            else:
                example = graph((17, bits(a, (61,)), 0), (427, bits(b, (61,)), 1, 2, 3, 4, 5, 6))
            agree(example, example)
            cases += 1
    assert cases == 338
    print("Checked", cases, "append examples on numbered boundaries")
