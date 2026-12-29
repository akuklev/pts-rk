"""Share a unary classifier among selected negative controls."""

from collections import defaultdict

from combine import interface


# Fixed control IDs before final grouping. The classifier costs one extra
# interaction at each of these controls and leaves all others unchanged.
GROUPS = (
    (172, 175, 189, 190, 195, 210, 223, 414, 584, 632, 748),
    (548, 568),
    (180, 183, 185, 187, 188, 193, 194, 606, 607, 620, 630, 657, 658, 698, 706, 713, 725),
    (182, 184, 198, 209, 217, 218, 413, 583, 608, 631, 714),
    (186, 191, 192, 196, 197, 199, 200),
)


def signature(row):
    wires = tuple(sorted(tuple(sorted(map(tuple, edge))) for edge in row["wires"]))
    return tuple(row["agents"]), wires


def partition(group, columns, tags):
    """Classify positive partners by arity and compatible replacements."""
    rows = {}
    for control in group:
        for positive, shape in columns[control].items():
            rows.setdefault(positive, {})[control] = shape

    # Start with the longest rows. Prefer a family with the largest
    # matching intersection. Disjoint families can still share codes
    # across different groups, since the control determines the group.
    families = defaultdict(list)
    for symbol, row in sorted(rows.items(), key=lambda entry: -len(entry[1])):
        options = families[tags[symbol]["arity"]]
        score, best = 0, None
        for existing, members in options:
            common = existing.keys() & row.keys()
            if len(common) > score and all(existing[k] == row[k] for k in common):
                best = existing, members
                score = len(common)
                if score == len(row):
                    break
        if best is None:
            options.append((row, [symbol]))
        else:
            existing, members = best
            existing.update(row)
            members.append(symbol)
    return families


def wrap(row, hosts):
    """Insert a classifier at each principal port of a selected control."""
    agents = row["agents"].copy()
    added = {}
    for i, symbol in enumerate(row["agents"]):
        if symbol in hosts:
            added[i] = len(agents)
            agents.append(hosts[symbol])
    assert len(agents) <= 15

    def redirect(i, port):
        return [added[i], 0] if port == 0 and i in added else [i, port]

    wires = [[redirect(*a), redirect(*b)] for a, b in row["wires"]]
    wires.extend([[[j, 1], [i, 0]] for i, j in added.items()])
    return dict(row, agents=agents, wires=wires)


def classify(table):
    tags = table["symbols"].copy()
    columns = defaultdict(dict)
    for row in table["rules"]:
        positive, negative = row["pair"]
        columns[negative][positive] = signature(row)

    hosts, codes, targets, rules = {}, {}, {}, {}
    for group in GROUPS:
        assert len(set(group)) == len(group) and not set(group) & hosts.keys()
        host = len(tags)
        tags.append(dict(positive=False, arity=1))
        hosts.update(dict.fromkeys(group, host))
        for arity, options in partition(group, columns, tags).items():
            for j, (controls, members) in enumerate(options):
                if (arity, j) not in codes:
                    codes[arity, j] = len(tags)
                    tags.append(dict(positive=True, arity=arity))
                code = codes[arity, j]
                # Forward all fields to the coded partner and send that
                # partner to the underlying control on the last slot.
                for member in members:
                    wires = [[[-1, arity], [0, 0]]]
                    wires.extend([[[-1, k], [0, k + 1]] for k in range(arity)])
                    rules[member, host] = dict(pair=[member, host], agents=[code], wires=wires)
                    for control in controls:
                        if member in columns[control]:
                            targets[member, control] = code

    assert not set(hosts) & interface(table)
    for row in table["rules"]:
        p, n = row["pair"]
        tagged = targets[p, n] if n in hosts else p
        replacement = wrap(dict(row, pair=[tagged, n]), hosts)
        first = rules.setdefault((tagged, n), replacement)
        assert signature(first) == signature(replacement)
    return dict(table, symbols=tags, rules=[rules[k] for k in sorted(rules)], rule_count=len(rules))
