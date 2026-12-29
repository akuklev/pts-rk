"""Start reading copied words and routing trie edges as soon as possible."""

from combine import emitter

# Entry and first buffered state of each word transducer after spines.extend.
ENTRIES = (875, 266, 410, 664, 566, 173, 297, 301, 169, 266, 232)
STATES = (799, 800, 801, 802, 803, 804, 805, 806, 876, 879, 882)


def flush(table):
    """Emit the result tuple on the first input bit. Keep only the open tails."""
    # Several templates share graph lists. Copy the rows we change to
    # preserve the reference for replay.
    tags = table["symbols"].copy()
    rules = {tuple(r["pair"]): r for r in table["rules"]}

    def detach(key):
        row = rules[key]
        rules[key] = dict(row, agents=row["agents"].copy())
        return rules[key]

    for m, (state, entry) in enumerate(zip(STATES, ENTRIES, strict=True)):
        first = state + 1 if m >= 8 else 885 + 2 * m
        family = (state, first, first + 1)
        one, zero, stop = (95, 96, 97) if m < 8 else (62, 63, 64)
        tag = rules[stop, state]["agents"][0]
        k = table["symbols"][tag]["arity"]
        last = 2 * k + 1  # k heads, k tails and one continuation

        def start(i, j):
            if i or j == 0:
                return [i, j]
            if j == last:
                return [k + 1, 0]
            return [k + 1, j] if j <= k else [0, j - k]

        for digit in (one, zero):
            row = detach((digit, entry))
            assert row["agents"][0] == state and len(row["agents"]) == k + 1
            row["agents"].append(tag)
            row["wires"] = [[start(*x), start(*y)] for x, y in row["wires"]]

        # Remove the wires that formerly carried heads and continuation.
        # The boundary numbering also depends on the arity of the input.
        def port(i, j, end):
            if i < 0:
                if not end and j == 0:
                    return [i, j]
                if j + int(end) <= k or j + int(end) == last:
                    return None
                return [i, j - k]
            if end:
                return None if i == 0 else [i - 1, j]
            if i == 0 and j:
                return None if j <= k or j == last else [i, j - k]
            return [i, j]

        for control in family:
            tags[control] = dict(positive=False, arity=k)
            for x in (one, zero, stop):
                row = detach((x, control))
                end = x == stop
                if end:
                    assert row["agents"][0] == tag
                    row["agents"].pop(0)
                edges = []
                for a, b in row["wires"]:
                    a, b = port(*a, end), port(*b, end)
                    assert (a is None) == (b is None)
                    if a is not None:
                        edges.append([a, b])
                row["wires"] = edges
    return dict(table, symbols=tags, rules=list(rules.values()))


def pipeline(source):
    """Prepare a separate routing agent for every remaining key digit."""
    table = flush(source)
    tags = table["symbols"]
    rules = {tuple(t["pair"]): t for t in table["rules"]}
    emit = emitter(tags, rules, replace=True)

    def label(arity):
        tags.append(dict(positive=False, arity=arity))
        return len(tags) - 1

    for tag, step, k, ret in [(225, 591, 1, 903), (248, 208, 1, 906), (271, 590, 0, 909)]:
        # Prepare holds the next tree, its future result root, an optional
        # payload, the overall root and the continuation.
        prep = label(4 + k)
        for digit in (63, 62):
            ix = 1 if digit == 63 else 2
            child = (21, -1, 2) if ix == 1 else (21, 1, -1)
            emit(digit, step, 0, (prep, ix, -1, *range(3, 3 + k), child, 3 + k))
            route = label(3)
            # Each route has a parent output, a request and a reply.
            emit(digit, prep, 0, (prep, -1, -2, *range(3, 5 + k)), 1, (route, 2, -1, -2))
            emit(21, route, ix - 1, 3, 2, (21, 4, 1) if ix == 1 else (21, 0, 4))
            if k:
                # A missing subtree needs a new path only during insertion.
                emit(57, route, (57,), 1, 0, (21, 2, (57,)) if ix == 1 else (21, (57,), 2))
            else:
                emit(57, route, (57,), 1, 0, 2)
        emit(64, prep, 0, (tag, (64,), *range(2, 2 + k), (ret, 2 + k, 1, 3 + k)))
    return dict(table, rules=[rules[x] for x in sorted(rules)], rule_count=len(rules))
