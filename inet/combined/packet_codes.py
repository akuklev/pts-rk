"""Two-part radix packets and constructor codes on the grouped alphabet."""

from check_pipeline import net, reducer
from combine import emitter, interface
from dispatch import partition, signature, wrap
from passes import fields
from replay import canonical, expand, step
from verify import check_table


# Each mask names its nonempty buckets. Both halves reuse the four packet
# labels whose odd buckets are empty, in the order empty, first, second, both.
PACKETS = (61, 38, 75, 558, 39, 17, 559, 6, 70, 560, 561, 7, 562, 134, 594, 67)
PARKED = (576, 218, 563, 564, 216, 210, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574)
EVEN = (0, 1, 4, 5)
HALF = tuple(PACKETS[i] for i in EVEN)
JOIN, RESUME, EDGE, LOOP = 231, 221, 144, 294
LEAF = 275
ODD_DIGITS = (53, 55, 56, 575)
PAIR, DELAY, OPEN = 559, 565, 568
WAIT = (308, 569, 564, 470)


def _rows(table):
    return {tuple(row["pair"]): row for row in table["rules"]}


def _table(source, tags, rows):
    result = dict(source, symbols=tags, rules=[rows[p] for p in sorted(rows)],
                  rule_count=len(rows))
    check_table(result)
    return result


def _retired_pairs():
    """Keep the operations on half packets and all unrelated uses of the same labels."""
    for mask, x in enumerate(PACKETS):
        for j, y in enumerate((*PARKED, JOIN, RESUME)):
            if mask in EVEN and (j in EVEN or j >= len(PARKED)):
                continue
            # The classifier also uses these six pairs.
            if y == 576 and x in (6, 134, 70, 67, 7, 75):
                continue
            yield x, y


def check_origins(classified, classes, table):
    """Check all preimages of the rules we retire or change, before reusing any slots."""
    def project(pairs):
        return {(classes[x], classes[y]) for x, y in pairs}

    source = set(_rows(classified))
    packets = {(x, y) for x in range(1104, 1120) for y in (1102, 1103, *range(1122, 1138))}
    leaves = {(x, 1121) for x in (56, 58, 59, 1146)}
    removed = set(_retired_pairs())
    changed = {(x, LEAF) for x in ODD_DIGITS}
    assert tuple(classes[i] for i in range(1104, 1120)) == PACKETS
    assert tuple(classes[i] for i in range(1122, 1138)) == PARKED
    assert (classes[1102], classes[1103], classes[1121]) == (JOIN, RESUME, LEAF)
    assert packets | leaves <= source
    assert removed | changed <= _rows(table).keys()
    others = project(source - packets - leaves)
    retained = {(x, y) for x in HALF for y in (JOIN, RESUME, *(PARKED[i] for i in EVEN))}
    assert removed == project(packets) - retained - others
    assert changed == project(leaves) and changed.isdisjoint(others)
    assert len(removed) == 258
    print("Exclusive packet origins", len(removed), "retired,", len(changed), "leaves")


def _fork(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return (EDGE, a, b)


def _split_packets(table):
    """Store buckets 0,2 directly or pair them with a nonempty packet for 1,3."""
    tags = table["symbols"].copy()
    # These seven agents occupy compatible slots in the physical alphabet.
    for label, arity in zip((PAIR, DELAY, OPEN, *WAIT), (2, 3, 3, 2, 3, 3, 4), strict=True):
        tag = dict(arity=arity, positive=label == PAIR)
        assert tags[label] == tag
        tags[label] = tag
    rows = _rows(table)
    for p in _retired_pairs():
        del rows[p]
    assert interface(table).isdisjoint((PAIR, DELAY, OPEN, *WAIT))
    emit = emitter(tags, rows)

    # Move the record to the odd packet. Preserve its tail and every other wire.
    for digit in ODD_DIGITS:
        key = digit, LEAF
        row = rows[key]
        bucket = row["agents"][0]
        assert bucket in (PACKETS[2], PACKETS[8])
        agents = [PAIR, *row["agents"][1:], HALF[0], HALF[1 if bucket == PACKETS[2] else 2]]
        odd = len(agents) - 1

        def move(port):
            return [odd, 1] if port == [0, 1] else port

        wires = [[move(a), move(b)] for a, b in row["wires"]]
        wires.extend([[[0, 1], [odd - 1, 0]], [[0, 2], [odd, 0]]])
        rows[key] = dict(pair=list(key), agents=agents, wires=wires)

    # If only one operand has an odd half, carry it through unchanged.
    # If both have one, launch both joins on separate wires.
    emit(PAIR, JOIN, 2, (DELAY, 0, 1, 3))
    for mask, packet in enumerate(HALF):
        count = mask.bit_count()
        parked = PARKED[EVEN[mask]]
        emit(PAIR, parked, 2 + count, (PAIR, -1, 1), 0, (parked, *range(2, 2 + count), -1))
        emit(packet, DELAY, 2 + count, (PAIR, -1, count + 1), count,
             (JOIN, (packet, *range(count)), -1))
    emit(PAIR, DELAY, 4, (PAIR, -1, -2), 2, (JOIN, 0, -1), 3, (JOIN, 1, -2))

    # Resume in bucket order, rebuilding the precise binary merge tree.
    emit(PAIR, RESUME, 0, (OPEN, 1, 2, 3))
    for mask, packet in enumerate(HALF):
        count = mask.bit_count()
        emit(packet, OPEN, count, (WAIT[mask], *range(count), count + 1, count + 2))
        for odd in (1, 2, 3):
            offset = odd.bit_count()
            a, c, _, _ = fields(mask, offset)
            b, d, _, _ = fields(odd, 0)
            end = count + offset
            emit(HALF[odd], WAIT[mask], end, (LOOP, _fork(_fork(a, b), _fork(c, d)), end + 1))
    return _table(table, tags, rows)


def _check_packets(table, result):
    """Give every field its own boundary slot, including equal-sized sibling packets."""
    arity = [s["arity"] for s in result["symbols"]]
    reference, reduce = reducer(table), reducer(result)

    def half(a, b):
        mask = int(a is not None) + 2 * int(b is not None)
        return (HALF[mask], *(t for t in (a, b) if t is not None))

    def packet(items):
        a, b, c, d = items
        if b is None and d is None:
            return half(a, c)
        return (PAIR, half(a, c), half(b, d))

    for mask, original in enumerate(PACKETS):
        left = fields(mask, 0)
        size = mask.bit_count()
        resume = (RESUME, size, size + 1)
        original_left = (original, *range(size))
        assert reduce(net((packet(left), resume))) == reference(net((original_left, resume)))
        for other in range(16):
            right = fields(other, size)
            end = size + other.bit_count()
            merged = [_fork(a, b) for a, b in zip(left, right)]
            original_right = (PACKETS[other], *range(size, end))
            original_merge = (PACKETS[mask | other], *(x for x in merged if x is not None))
            joined = net((original_left, (JOIN, original_right, end)))
            assert reference(joined) == canonical(net((original_merge, end)), arity)
            want = packet(merged)
            state = net((packet(left), (JOIN, packet(right), end)))
            assert reduce(state) == canonical(net((want, end)), arity), (mask, other)
    for digit in ODD_DIGITS:
        size = 0 if digit == 56 else 1
        tail = {56: (56,), 575: (55, (55, 0))}.get(digit, 0)
        items = [None] * 4
        items[3 if digit == 53 else 1] = (15, tail, size)
        actual = net(((digit, *range(size)), (LEAF, size, size + 1)))
        assert reduce(actual) == canonical(net((packet(items), size + 1)), arity)
    print("Checked 256 packet joins, 16 resumes and 4 odd-bucket leaves")


# Five controls whose partners give many identical replies.
CONTROLS = (172, 173, 431, 177, 174)
CLASSIFIER = 373
BINARY = (*range(29, 38), 43, 44)
UNARY = (77, 78, 80, 81, 82, 84, 85, 86, 88, 97, 98, 99, 100, 101, 102, 105, 106, 108, 109, 110)
DISCARD, ERASE = 302, 195


def _check_two_steps(state, first, remaining, rows, tags, expected):
    """Contract exactly two internal pairs, keeping every boundary port fixed."""
    arity = [t["arity"] for t in tags]

    def contract(graph, i, j):
        nodes, _ = graph
        if not tags[nodes[i]]["positive"]:
            i, j = j, i
        return step(graph, i, j, rows[nodes[i], nodes[j]], arity)

    graph = contract(state, 0, first)
    edges = graph[1]
    peer = dict(edges + [(v, u) for u, v in edges])
    node, port = peer[remaining, 0]
    assert node >= 0 and port == 0
    graph = contract(graph, remaining, node)
    target = expand(expected["agents"], expected["wires"], {})
    assert canonical(graph, arity) == canonical(target, arity)


def _classify(table):
    """Share one principal classifier, preserving all the partner's fields."""
    tags = table["symbols"]
    assert interface(table).isdisjoint((*CONTROLS, CLASSIFIER))
    assert tags[CLASSIFIER] == dict(positive=False, arity=1)
    old = _rows(table)
    hosts = dict.fromkeys(CONTROLS, CLASSIFIER)
    columns = {n: {} for n in CONTROLS}
    for (x, y), row in old.items():
        if y in hosts:
            columns[y][x] = signature(row)

    codes, rows = {}, {}
    for arity, groups in partition(CONTROLS, columns, tags).items():
        for _, members in groups:
            code = members[0]
            for x in members:
                assert (x, CLASSIFIER) not in old
                codes[x] = code
                wires = [[[-1, arity], [0, 0]]]
                wires.extend([[[-1, k], [0, k + 1]] for k in range(arity)])
                rows[x, CLASSIFIER] = dict(pair=[x, CLASSIFIER], agents=[code], wires=wires)
    for (x, y), row in old.items():
        p = codes[x] if y in hosts else x
        updated = wrap(dict(row, pair=[p, y]), hosts)
        first = rows.setdefault((p, y), updated)
        assert signature(first) == signature(updated)

    total = 0
    for y, column in columns.items():
        for x in column:
            m, n = tags[x]["arity"], tags[y]["arity"]
            state = net(((x, *range(m)), (CLASSIFIER, (y, *range(m, m + n)))))
            _check_two_steps(state, 1, 2, rows, tags, wrap(old[x, y], hosts))
            total += 1
    print("Checked", total, "classifier cases on", len(CONTROLS), "controls")
    return _table(table, tags, rows)


def _encode(table, family, box, codes):
    """Store a constructor family under a common label with one nullary tag.

    The first interaction can read the common fields directly. A second
    interaction either discards the tag or uses it to select a replacement.
    """
    old = _rows(table)
    tags = table["symbols"].copy()
    size = tags[box]["arity"] - 1
    assert tags[box]["positive"] and tags[DISCARD] == dict(positive=False, arity=0)
    protected = interface(table)
    assert protected.isdisjoint((*family, box, DISCARD))
    assert set(codes) == set(family) and len(set(codes.values())) == len(family)
    for x in family:
        assert tags[x] == dict(positive=True, arity=size)
        tags[x] = dict(positive=True, arity=0)
    callers = {y for x, y in old if x in codes}
    assert all((box, y) not in old for y in callers)

    def embed(row):
        agents, wires = row["agents"].copy(), row["wires"].copy()
        for i, x in enumerate(row["agents"]):
            if x in codes:
                agents[i] = box
                wires.append([[i, size + 1], [len(agents), 0]])
                agents.append(codes[x])
        return dict(row, agents=agents, wires=wires)

    rows = {p: embed(r) for p, r in old.items() if p[0] not in codes}
    emit = emitter(tags, rows)
    for tag in codes.values():
        assert tags[tag] == dict(positive=True, arity=0)
        empty = dict(pair=[tag, DISCARD], agents=[], wires=[])
        first = rows.setdefault((tag, DISCARD), empty)
        assert first == empty

    # A tag-insensitive reply needs one extra boundary slot for the tag.
    def discard(row):
        def lift(port):
            i, j = port
            return [-1, j + 1] if i < 0 and j >= size else port

        wires = [[lift(a), lift(b)] for a, b in row["wires"]]
        wires.append([[-1, size], [len(row["agents"]), 0]])
        return dict(row, agents=row["agents"] + [DISCARD], wires=wires)

    # Keep copy, erasure, trie and classifier controls separate. Select
    # an available receiver only when every private tag is collision-free.
    reserved = protected | callers | {153, 188, 175, ERASE, 475, 372, 467, 418, *CONTROLS}
    receivers = {}
    for y in sorted(callers):
        examples = tuple((x, signature(old[x, y])) for x in family if (x, y) in old)
        # Consume the binary constructor's tag before forking the erasers.
        # This avoids running a tag disposal in parallel with both children.
        if len({s for _, s in examples}) == 1 and y != ERASE:
            response = discard(embed(old[examples[0][0], y]))
            rows[box, y] = dict(response, pair=[box, y])
            continue

        arity = size + tags[y]["arity"]
        key = arity, examples
        if key not in receivers:
            control = next(i for i, t in enumerate(tags)
                           if t == dict(positive=False, arity=arity) and i not in reserved
                           and all((v, i) not in rows for v in codes.values()))
            receivers[key] = control
            reserved.add(control)
            for x, _ in examples:
                tag = codes[x]
                rows[tag, control] = dict(embed(old[x, y]), pair=[tag, control])
        emit(box, y, size, (receivers[key], *range(size), *range(size + 1, arity + 1)))

    total = 0
    for (x, y), row in old.items():
        if x not in codes:
            continue
        lhs = net(((box, *range(size), (codes[x],)), (y, *range(size, size + tags[y]["arity"]))))
        _check_two_steps(lhs, 2, 1, rows, tags, embed(row))
        total += 1
    print("Checked", total, "replies for", len(family), "constructors of arity", size)
    return _table(table, tags, rows)


def reduce_table(table):
    """Install packet and constructor codes with open-graph replay at each step."""
    split = _split_packets(table)
    _check_packets(table, split)
    classified = _classify(split)
    binary = _encode(classified, BINARY, 9, {x: x for x in BINARY})
    # The two families use separate receivers for shared tags. The discard
    # operation acts identically on every tag.
    codes = {x: x for x in UNARY}
    codes.update(zip(UNARY, BINARY))
    unary = _encode(binary, UNARY, 560, codes)
    counts = [t["rule_count"] for t in (split, classified, binary, unary)]
    assert counts == [10162, 10143, 10094, 9994]
    return unary
