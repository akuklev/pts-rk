"""Replay block operations on open wires and check their preimages before sharing."""

from itertools import product

from combine import emitter
from dispatch import GROUPS
from replay import canonical, step


def check_domains(union, partition, classes, original_classes):
    """Trace trie constructors, observers and guarded copies through the two label maps."""
    rules = {tuple(r["pair"]): r["agents"] for r in union["rules"]}
    # An insertion into an empty subtree allocates the path. Follow the
    # continuation to the constructor returned to the calling context.
    entries = {(x, y) for x, y in rules
               if original_classes[x] == 57 and original_classes[y] in (225, 248)}
    assert entries == {(939, 3211), (1291, 5621), (849, 3918), (1626, 6427)}
    for empty, insert in sorted(entries):
        scan, = rules[empty, insert]
        branches = set()
        for (x, y), agents in rules.items():
            if y != scan or original_classes[x] not in (62, 63):
                continue
            assert agents[:2] == [empty, insert] and agents[3:] == [empty]
            frame = agents[2]
            reply, = (body for (_, control), body in rules.items() if control == frame)
            branches.add(reply[1])
        branch, = branches
        assert original_classes[branch] == 21
        partners = {original_classes[y] for x, y in rules if x == branch}
        assert partners <= {225, 248, 271, 231}
    assert [classes[k] for k in (21, 57, 225, 248, 271, 231)] == [18, 54, 189, 202, 220, 195]

    # Exclude controls reached through classifiers. Direct walks must
    # receive their packed zeros from the intended bit alphabet.
    pairs = {tuple(r["pair"]): r["agents"] for r in partition["rules"]}
    classified = {control for group in GROUPS for control in group}

    def direct(a, b):
        return {(x, y) for x, y in pairs
                if classes[x] == a and classes[y] == b and y not in classified}

    # A shared label can also copy other kinds of data. At the five
    # guarded entries it must stand for a copier of this word alphabet.
    assert [classes[x] for x in (62, 63, 64, 919)] == [59, 60, 61, 527]
    for entry, source, copier in ((376, 232, 882), (379, 169, 876), (528, 266, 879),
                                  (385, 572, 882), (390, 577, 882)):
        assert classes[copier] == 475
        assert {x for x, y in pairs if y == copier} == {62, 63, 64, 919}
        for digit in (62, 63):
            assert direct(classes[digit], entry) == {(digit, source)}
            assert pairs[digit, source][0] == copier

    for walk, source, turn in ((153, 910, 911), (188, 913, 914), (175, 916, 917)):
        assert direct(527, walk) == {(919, source)}
        assert pairs[919, source] == [turn, turn, source, turn]
        for k in (turn, turn + 1):
            assert {x for x, y in pairs if y == k} == {21, 57}
            assert classes[k] in (402, 357, 508, 564)
    assert direct(54, 402) == {(57, 911), (57, 914)}
    print("Verified five copy entries, four trie insertion sites and three triple walks")


def spellings():
    """Interpret private labels in the original alphabet, independently of the builder."""
    def word(bits, tail):
        for bit in reversed(bits):
            tail = (bit, tail)
        return tail

    # A tuple is rooted at the principal port. Integers 0,1,... denote
    # successive auxiliary ports. Two equal negative integers form a wire.
    # An identity contains just the auxiliary port it connects to.
    images = {619: 0, 623: 0, 527: word((60,) * 3, 0)}
    for label, original, arity in ((620, 475, 2), (621, 195, 1), (622, 418, 1),
                                   (645, 153, 5), (646, 188, 5), (647, 175, 4),
                                   (654, 352, 2), (655, 475, 2)):
        images[label] = (original, *range(arity))

    # A copy with a buffered prefix already owes that prefix to both
    # outputs. The two outstanding suffixes are still supplied by 475.
    short = [w for n in range(3) for w in product((60, 59), repeat=n)]
    pending = dict(enumerate(short, 624))
    pending.update({652: (60,) * 3, 372: (60,), 467: (60, 60)})
    for label, bits in pending.items():
        images[label] = ([(475, -1, -2), 0, word(bits, -1), 1, word(bits, -2)]
                         if bits else (475, 0, 1))
    for label, bits in enumerate(product((60, 59), repeat=3), 631):
        images[label] = word(bits, 0)
    for label, bits in enumerate(short[1:], 639):
        images[label] = word(bits, (61,))
    images[653] = word((60,) * 3, (61,))

    images[648] = (18, 0, (54,))
    images[649] = (18, (18, (18, 0, (54,)), (54,)), (54,))
    for label, turn in ((650, 402), (651, 508)):
        images[label] = (turn, 0, (turn, -1, (turn, -2, 1, 2), -2), -1)
    assert set(range(619, 656)) <= images.keys()
    return images


def expansion(tags, images):
    """Compile each spelling once. Splice its principal and auxiliaries into a row."""
    parts = {}
    for symbol, pattern in images.items():
        arity = tags[symbol]["arity"]
        if pattern == 0:
            assert arity == 1
            parts[symbol] = None
            continue
        # The extra boundary slot numbered arity holds the principal.
        # The pair only names a scratch row for the term compiler.
        terms = pattern if isinstance(pattern, list) else [pattern]
        scratch = {}
        emitter(tags, scratch)(59, 195, arity, *terms)
        parts[symbol] = scratch[59, 195]

    def expand(row):
        nodes, edges, ports, jump = {}, [], {}, {}
        for i, symbol in enumerate(row["agents"]):
            offset = len(nodes)
            arity = tags[symbol]["arity"]
            if symbol not in parts:
                nodes[offset] = symbol
                for port in range(arity + 1):
                    ports[i, port] = offset, port
            elif parts[symbol] is None:
                jump[i, 0], jump[i, 1] = (i, 1), (i, 0)
            else:
                part = parts[symbol]
                nodes.update({offset + j: x for j, x in enumerate(part["agents"])})
                for (u, p), (v, q) in part["wires"]:
                    if u < 0:
                        u, p, v, q = v, q, u, p
                    if v < 0:
                        ports[i, 0 if q == arity else q + 1] = offset + u, p
                    else:
                        edges.append(((offset + u, p), (offset + v, q)))

        # Bypass markers and decoders, checking that every bypass lies
        # on a path between real ports, including the numbered boundary.
        peer = {}
        for a, b in row["wires"]:
            peer[tuple(a)], peer[tuple(b)] = tuple(b), tuple(a)
        used = set()
        for a, b in peer.items():
            if a in jump:
                continue
            while b in jump:
                assert b not in used
                used.add(b)
                b = peer[jump[b]]
            if a < b:
                edges.append((ports.get(a, a), ports.get(b, b)))
        assert used == jump.keys()
        return nodes, edges

    return expand


def replay_pairs(tags, source, cases, images, *, partial=False):
    """Expand both sides of each reaction, reduce, then compare with fixed ports."""
    arity = [t["arity"] for t in tags]
    expand = expansion(tags, images)

    def normalize(row, respond):
        state = expand(row)
        for _ in range(128):
            nodes, edges = state
            for (i, p), (j, q) in edges:
                if min(i, j) < 0 or p or q:
                    continue
                if not tags[nodes[i]]["positive"]:
                    i, j = j, i
                pair = nodes[i], nodes[j]
                if partial and pair not in source:
                    continue
                body, links = expand(source[pair])
                rule = dict(agents=list(body.values()), wires=links)
                state = step(state, i, j, rule, arity)
                break
            else:
                if not respond:
                    return canonical(state, arity)
                # The sole surviving child is open. Verify the eraser
                # reaches that child and compare the contexts after it
                # replies with the completion token.
                peer = dict(edges + [(v, u) for u, v in edges])
                child, port = peer[-1, 0]
                assert nodes[child] == 195 and port == 0
                reply = peer[child, 1]
                nodes[child] = 145
                edges = [(u, v) for u, v in edges if child not in (u[0], v[0])]
                state = nodes, edges + [((child, 0), reply)]
                respond = False
        raise AssertionError("excessive local replay")

    for (x, y), row in cases.items():
        boundary = [(i, p) for i, label in enumerate((x, y))
                    for p in range(1, arity[label] + 1)]
        wires = [((0, 0), (1, 0))] + [(p, (-1, k)) for k, p in enumerate(boundary)]
        start = dict(agents=[x, y], wires=wires)
        respond = x in (648, 649) and y == 195
        assert normalize(start, respond) == normalize(row, respond), (x, y)


def check_words(narrow, packed):
    """Check all defined digit spellings, exposed consumers and private equations."""
    tags = packed["symbols"]
    assert len(tags) == 656 and tags[:619] == narrow["symbols"]
    source = {tuple(r["pair"]): r for r in narrow["rules"]}
    target = {tuple(r["pair"]): r for r in packed["rules"]}
    assert source.keys() <= target.keys() and len(target) == packed["rule_count"]

    # On a partially defined source alphabet, an unavailable contact
    # remains visible on both sides of the comparison.
    digits = {527: (60, (60, (60, 0))), 575: (55, (55, (55, 0)))}
    cases = {p: r for p, r in source.items() if p[0] in digits}
    replay_pairs(tags, source, cases, digits, partial=True)
    print(f"Verified {len(cases)} existing digit reactions")

    assert {y for x, y in source if x in (59, 60, 527)} <= {y for x, y in target if x == 619}
    for control in (620, 621, 622, 623, 645, 646, 647, 654):
        assert {61, *range(631, 645), 653} == {x for x, y in target if y == control}
    for buffer in (*range(624, 631), 652, 655):
        assert {59, 60, 61, 527, 619} == {x for x, y in target if y == buffer}

    assert source[54, 195]["agents"] == [145]
    assert source[54, 195]["wires"] == [[[0, 0], [-1, 0]]]
    assert source[145, 399]["agents"] == []
    assert source[145, 399]["wires"] == [[[-1, 0], [-1, 1]]]
    changed = {p: r for p, r in target.items() if source.get(p) != r}
    replay_pairs(tags, source, changed, spellings())
    print(f"Checked {len(changed)} block and trie reactions including two child replies")
