"""Share a unary classifier among selected negative controls."""

from collections import defaultdict

from combine import interface


# Fixed control IDs before final grouping. The classifier costs one extra
# interaction at each of these controls and leaves all others unchanged.
GROUPS = (
    (
        172, 175, 189, 190, 195, 210, 223, 414, 584, 632, 748, 415, 515, 506, 355, 668, 1003, 649,
        655, 380, 357, 377, 760, 873, 254, 973, 691, 490, 497, 503, 524, 530, 484, 474, 481, 462,
        451, 445, 438, 696, 708, 736, 754, 988, 665, 768, 967, 617, 207, 596, 734, 773, 992, 1015,
        614, 752, 283, 277, 294, 432, 513, 511, 345, 384, 653, 684, 354, 365, 761, 867, 242, 234,
        689, 488, 495, 501, 522, 528, 482, 471, 479, 460, 467, 443, 449, 442, 702, 718, 741, 421,
        391, 672, 766, 963, 1002, 164, 205, 594, 732, 204, 990, 1013, 612, 742, 280, 993, 428,
        624, 300, 517, 509, 363, 557, 382, 651, 348, 359, 340, 255, 777, 238, 235, 401, 486, 493,
        499, 520, 526, 532, 762, 477, 458, 464, 455, 447, 440, 700, 710, 739, 399, 397, 764, 770,
        971, 162, 419, 598, 730, 202, 775, 1008, 610, 715, 278, 286, 429, 220, 299, 854, 605, 539,
        853, 179, 224,
    ),
    (
        548, 568, 431, 518, 510, 820, 686, 383, 652, 352, 362, 342, 256, 864, 239, 233, 688, 487,
        494, 500, 521, 527, 996, 763, 478, 459, 466, 456, 448, 441, 701, 717, 740, 402, 977, 765,
        771, 1001, 163, 561, 599, 731, 203, 982, 1009, 611, 716, 279, 291, 534, 625, 979, 516,
        507, 361, 778, 381, 650, 666, 347, 358, 331, 776, 237, 900, 212, 995, 492, 498, 519, 525,
        531, 485, 475, 457, 463, 452, 446, 439, 697, 709, 738, 398, 394, 671, 769, 969, 161, 416,
        597, 729, 201, 774, 1007, 609, 705, 759, 284, 275, 364, 491, 514, 505, 512, 351, 648, 654,
        379, 356, 366, 994, 870, 243, 972, 690, 489, 496, 502, 523, 529, 483, 472, 480, 461, 450,
        444, 949, 695, 703, 719, 749, 558, 986, 767, 965, 288, 293, 206, 595, 733, 772, 984, 1014,
        613, 743, 281, 276, 221, 338, 435, 555, 436, 306, 433, 322, 329, 334, 437, 307, 325, 755,
        321, 326, 604, 635, 470, 333, 712, 337, 434, 211, 550, 750, 554, 569,
    ),
    (
        180, 183, 185, 187, 188, 193, 194, 606, 607, 620, 630, 657, 658, 698, 706, 713, 725, 659,
        744,
    ),
    (
        182, 184, 198, 209, 217, 218, 413, 583, 608, 631, 714, 208,
    ),
    (
        186, 191, 192, 196, 197, 199, 200,
    ),
)

# Positive spellings of three identical digits in the two specialization stages.
TRIPLES = {919: 63, 926: 96, 1146: 58}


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
        if positive not in TRIPLES:
            columns[negative][positive] = signature(row)

    hosts, codes, targets, rules = {}, {}, {}, {}
    for i, group in enumerate(GROUPS):
        assert len(set(group)) == len(group) and not set(group) & hosts.keys()
        host = len(tags)
        tags.append(dict(positive=False, arity=1))
        hosts.update(dict.fromkeys(group, host))
        for arity, options in partition(group, columns, tags).items():
            # Stagger the codes to leave more compatible labels for the
            # final grouping. The control disambiguates overlapping codes.
            for j, (controls, members) in enumerate(options, start=8 * max(0, i - 2)):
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
        if p in TRIPLES and n in hosts:
            # Expose the first digit to the classifier, threading the
            # two remaining digits back to the original input tail.
            digit = TRIPLES[p]
            host = hosts[n]
            agents = [targets[digit, n], digit, digit]
            wires = [[[-1, 1], [0, 0]], [[0, 1], [1, 0]], [[1, 1], [2, 0]], [[2, 1], [-1, 0]]]
            expanded = dict(pair=[p, host], agents=agents, wires=wires)
            first = rules.setdefault((p, host), expanded)
            assert first == expanded
            continue
        tagged = targets[p, n] if n in hosts else p
        replacement = wrap(dict(row, pair=[tagged, n]), hosts)
        first = rules.setdefault((tagged, n), replacement)
        assert signature(first) == signature(replacement)
    return dict(table, symbols=tags, rules=[rules[k] for k in sorted(rules)], rule_count=len(rules))
