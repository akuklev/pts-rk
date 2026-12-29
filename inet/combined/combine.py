"""Join the two serial checkers and share their symbols by a checked map."""

from collections import defaultdict, deque

from check_prefix import check_dispatch


def wires(graph):
    return sorted(sorted(edge) for edge in graph["wires"])


def audit(source, target):
    """Infer a surjective map from public wiring, independent of the packing plan."""
    assert source["width_multiplier"] == target["width_multiplier"] == 2
    assert source["format"] == target["format"]
    image = {}
    queue = deque()

    def learn(x, y):
        if x not in image:
            queue.append(x)
            image[x] = y
        assert source["symbols"][x] == target["symbols"][y]
        assert image[x] == y, ("inconsistent image", x, y)

    def match(a, b):
        assert len(a["agents"]) == len(b["agents"]) and wires(a) == wires(b)
        for x, y in zip(a["agents"], b["agents"]):
            learn(x, y)

    for x, y in zip(source["input"]["digits"], target["input"]["digits"]):
        learn(x, y)
    learn(source["input"]["end"], target["input"]["end"])
    match(source["input"]["controller"], target["input"]["controller"])
    for verdict in ("accept", "reject"):
        match(source["output"][verdict], target["output"][verdict])

    lookup = {tuple(r["pair"]): r for r in target["rules"]}
    rows = defaultdict(list)
    for rule in source["rules"]:
        for symbol in rule["pair"]:
            rows[symbol].append(rule)
    seen, covered = set(), set()
    while queue:
        for rule in rows[queue.popleft()]:
            x, y = rule["pair"]
            if x in image and y in image and (x, y) not in seen:
                key = image[x], image[y]
                match(rule, lookup[key])
                seen.add((x, y))
                covered.add(key)
    assert len(seen) == len(source["rules"]) and len(image) == len(source["symbols"])
    assert covered == set(lookup) and len(covered) == len(target["rules"])
    assert set(image.values()) == set(range(len(target["symbols"])))
    print(f"Checked {len(image)} symbols, {len(seen)} rules -> "
          f"{len(target['symbols'])} symbols, {len(covered)} rules")
    return image


def synchronize(table, erase, done, pending):
    """Launch all children immediately and join their completion signals."""
    tags = table["symbols"]
    wait = {}
    for rule in list(table["rules"]):
        x, y = rule["pair"]
        k = tags[x]["arity"]
        if y != erase or k == 0:
            continue
        # Only transform the exact pending-chain template.
        assert rule["agents"] == [done] + [pending] * k
        expected = [[[0, 0], [1, 0]], [[k, 2], [-1, k]]]
        expected += [[[i + 1, 1], [-1, i]] for i in range(k)]
        expected += [[[i, 2], [i + 1, 0]] for i in range(1, k)]
        assert wires(rule) == sorted(sorted(e) for e in expected)

        for n in range(len(wait) + 2, k + 1):
            wait[n] = len(tags)
            tags.append(dict(positive=False, arity=n))
            if n == 2:  # Forward the final child's result.
                agents, edges = [], [[[-1, 0], [-1, 1]]]
            else:
                agents = [wait[n - 1]]
                edges = [[[-1, i], [0, i]] for i in range(n)]
            table["rules"].append(dict(pair=[done, wait[n]], agents=agents, wires=edges))

        rule["agents"] = [erase] * k + ([wait[k]] if k > 1 else [])
        edges = [[[-1, i], [i, 0]] for i in range(k)]
        if k == 1:
            edges.append([[0, 1], [-1, 1]])
        else:
            edges.extend([[i, 1], [k, i]] for i in range(k))
            edges.append([[k, k], [-1, k]])
        rule["wires"] = edges


def emitter(tags, rules, *, replace=False):
    """Compile nested term equations with optionally shared open ends.

    Each tuple describes a symbol and its children. Nonnegative integers
    index the boundary slots. Two occurrences of the same negative integer
    mean that the exposed ports connect directly across the two terms.
    """
    def emit(a, b, *terms):
        assert replace or (a, b) not in rules
        assert tags[a]["positive"] and not tags[b]["positive"]
        assert terms and len(terms) % 2 == 0
        agents, edges, holes = [], [], {}

        def wire(u, v):
            if isinstance(u, int):
                u, v = v, u
            assert not isinstance(u, int)
            if isinstance(v, int):
                if v not in holes:
                    holes[v] = u
                    return
                v = holes.pop(v)
            edges.append([u, v])

        def root(term):
            if isinstance(term, int):
                return term if term < 0 else [-1, term]
            symbol, *children = term
            assert len(children) == tags[symbol]["arity"]
            index = len(agents)
            agents.append(symbol)
            for port, child in enumerate(children, 1):
                wire([index, port], root(child))
            return [index, 0]

        for first, second in zip(terms[::2], terms[1::2]):
            wire(root(first), root(second))
        assert not holes and len(agents) <= 15
        rules[a, b] = dict(pair=[a, b], agents=agents, wires=edges)

    return emit


def dispatch(compact, tree):
    """Splice a fixed prefix inspection into the grouped-word reader."""
    tags = compact["symbols"]
    rules = {tuple(rule["pair"]): rule for rule in compact["rules"]}

    def label(positive, arity):
        tags.append(dict(positive=positive, arity=arity))
        return len(tags) - 1

    # These are the interface IDs of the two supplied initial compilations.
    end, zero, one, cell = 4489, 4488, 4486, 4474
    wrap, drop, outer, inner = 4471, 4476, 4490, 4491
    assert compact["input"]["digits"] == [zero, one] and compact["input"]["end"] == end
    assert compact["input"]["controller"]["agents"][-2:] == [outer, inner]
    assert rules[end, drop]["agents"] == [wrap, end]
    assert rules[end, 4473]["agents"] == [4479, cell]
    assert tree["input"]["digits"] == [1608, 1607] and tree["input"]["end"] == 1605
    assert tree["input"]["controller"]["agents"][-2:] == [3326, 4451]
    mapping = {1605: end, 1608: zero, 1607: one, 1610: cell, 4453: 4492, 4454: 4493}
    for verdict in ("accept", "reject"):
        result = tree["output"][verdict]["agents"][0]
        assert compact["output"][verdict]["agents"] == [mapping[result]]
    for i, symbol in enumerate(tree["symbols"]):
        if i not in mapping:
            mapping[i] = label(**symbol)
        assert tags[mapping[i]] == symbol
    for rule in tree["rules"]:
        pair = tuple(mapping[i] for i in rule["pair"])
        assert pair not in rules
        agents = [mapping[i] for i in rule["agents"]]
        rules[pair] = dict(pair=list(pair), agents=agents, wires=rule["wires"])

    emit = emitter(tags, rules)

    def prefix(rest, value, count=6):
        for i in reversed(range(count)):
            rest = ((zero, one)[(value >> i) & 1], rest)
        return rest

    def cells(words, tail):
        for word in reversed(words):
            tail = (cell, word, tail)
        return tail

    def fallback(a, b, words, tail, out):
        emit(a, b, cells(words, tail), (wrap, (end,), out))

    # Save five whole words, then read the low six bits of words 1 and 5.
    peek = [label(False, i + 1) for i in range(5)]
    inspect = [[label(False, 6) for _ in range(6)] for _ in range(2)]
    restore, win, finish = label(False, 7), label(True, 6), label(True, 1)
    del rules[end, drop]
    emit(end, drop, 0, (peek[0], 1))
    for j, state in enumerate(peek):
        fallback(end, state, list(range(j)), (end,), j)
        if j < 4:
            emit(cell, state, 1, (peek[j + 1], *range(2, j + 2), 0, j + 2))
        else:
            emit(cell, state, 2, (inspect[0][0], 3, 4, 5, 0, 1, 6))

    entry, empty_library, judgment, empty_context = 57, 56, 48, 40
    for h, value in enumerate((entry, empty_library)):
        for j, state in enumerate(inspect[h]):
            for tag in (zero, one, end):
                n = tags[tag]["arity"]
                u, v, w, other, tail, out = range(n, n + 6)
                if tag == (zero, one)[(value >> j) & 1]:
                    if j < 5:
                        emit(tag, state, 0, (inspect[h][j + 1], u, v, w, other, tail, out))
                    elif h == 0:
                        emit(tag, state, other, (inspect[1][0], u, v, w, 0, tail, out))
                    else:
                        emit(tag, state, (win, u, v, w, other, prefix(0, empty_context), tail), out)
                else:
                    # Restore every consumed bit before entering the general checker.
                    word = prefix((end,) if tag == end else (tag, 0), value, j)
                    if h == 0:
                        fallback(tag, state, [word, u, v, w, other], tail, out)
                    else:
                        emit(tag, state, (end,), (restore, u, v, w, other, word, tail, out))
    fallback(end, restore, [prefix(3, entry), 0, 1, 2, 4], 5, 6)

    # Reuse the output wire and retain both high parts, even on malformed inputs.
    emit(win, outer, (finish, cells([prefix(3, judgment), 0, 1, 2, 4], 5)), 6)
    emit(finish, inner, 0, (mapping[3302], (end,), (mapping[3326], (mapping[4451], 1))))
    check_dispatch(tags, rules, mapping)
    compact["rules"] = list(rules.values())


def interface(table):
    reader = table["input"]
    return set(reader["controller"]["agents"] + reader["digits"] + [reader["end"]]
               + [g["agents"][0] for g in table["output"].values()])


def rename(table, names, rules):
    """Rename symbols, checking every collision of two defined interactions."""
    tags = [None] * (1 + max(names.values()))
    for i, j in names.items():
        assert 0 <= j < len(tags)
        symbol = table["symbols"][i]
        assert tags[j] is None or tags[j] == symbol
        tags[j] = symbol
    assert all(tags)

    def graph(g):
        return dict(g, agents=[names[i] for i in g["agents"]])

    reader = table["input"]
    new_reader = dict(digits=[names[i] for i in reader["digits"]],
                      end=names[reader["end"]], controller=graph(reader["controller"]))
    outputs = {k: graph(g) for k, g in table["output"].items()}
    rows = {}
    for r in rules:
        key = tuple(names[i] for i in r["pair"])
        row = dict(graph(r), pair=list(key))
        first = rows.setdefault(key, row)
        assert first["agents"] == row["agents"] and wires(first) == wires(row), key
    return dict(table, symbols=tags, input=new_reader, output=outputs,
                rules=[rows[key] for key in sorted(rows)], rule_count=len(rows))


def combine(compact, tree):
    synchronize(compact, 1267, 1283, 1284)
    synchronize(compact, 2401, 2439, 2440)
    synchronize(tree, 4433, 4434, 4435)
    synchronize(tree, 4439, 4440, 4441)
    boundary = len(compact["symbols"])
    dispatch(compact, tree)
    # Reachability by closure on labels, independent of any sample run.
    live = interface(compact)
    while True:
        rows = [r for r in compact["rules"] if all(i in live for i in r["pair"])]
        more = {i for r in rows for i in r["agents"]} - live
        if not more:
            break
        live.update(more)
    order = sorted(live, key=lambda i: (not compact["symbols"][i]["positive"], i))
    names = {old: new for new, old in enumerate(order)}
    return rename(compact, names, rows), order, boundary


def share(table, classes):
    assert len(classes) == len(table["symbols"])
    assert set(classes) == set(range(760))
    for i in interface(table):
        assert classes.count(classes[i]) == 1
    packed = rename(table, dict(enumerate(classes)), table["rules"])
    assert audit(table, packed) == dict(enumerate(classes))
    return packed
