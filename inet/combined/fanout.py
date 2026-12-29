"""Balanced fanout of complete address and value words.

Apply after reader installation and unary specialization, before final
port pruning. Symbol numbers refer to the unclassified machine.
"""

from combine import emitter

NIL = (59,)


def zeros(n, tail):
    for _ in range(n):
        tail = (58, tail)
    return tail


def fanout(table, block=7):
    """Replace repeated bit scans for address-first, fixed-width lookups."""
    tags = table['symbols'].copy()
    rules = {tuple(r['pair']): r for r in table['rules']}
    emit = emitter(tags, rules, replace=True)

    def label(arity, pos=False):
        tags.append(dict(positive=pos, arity=arity))
        return len(tags) - 1

    # Build the fanout circuit as the traversal returns. A packet holds
    # the input socket, result and outgoing writer, omitting absent fields.
    # A subtree either contains only readers, starts with a reader and
    # later writes, or starts with a writer. Park each left packet at
    # its right sibling until both are ready.
    run = label(2)
    join = label(2)
    root = label(2)
    readers = label(2, True)
    mixed = label(3, True)
    writer = label(2, True)
    left_read = label(3)
    left_mixed = label(4)
    left_write = label(3)
    dup = label(2)
    for tag in (24, 20, 21):
        emit(tag, run, 0, (run, -2, (join, -1, 3)), 1, (run, -3, -1), 2, (dup, -2, -3))
    emit(readers, join, 2, (left_read, 0, 1, 3))
    emit(mixed, join, 3, (left_mixed, 0, 1, 2, 4))
    emit(writer, join, 2, (left_write, 0, 1, 3))

    # Nine ways to join two packets. Share the stream only when needed.
    # Label 290 combines the two delayed results, while 231 and 586
    # erase unused words and wait for confirmation.
    emit(readers, left_read, 3, (290, 1, -1), 4, (readers, (dup, 2, 0), -1))
    emit(mixed, left_read, 4, (290, 1, -1), 5, (mixed, (dup, 3, 0), -1, 2))
    emit(readers, left_mixed, 3, (290, 1, -1), 4, (dup, 0, -2), 5, (mixed, 2, -1, -2))
    emit(mixed, left_mixed, 4, (290, 1, -1), 5, 0, 6, (mixed, 3, -1, 2))
    emit(writer, left_read, 3, (290, 0, -1), 4, (mixed, 2, -1, 1))
    emit(writer, left_mixed, 3, (290, 0, -1), 4, (231, (586, -1, -2)), 5, (mixed, 2, -2, 1))
    emit(writer, left_write, 2, (290, 0, -1), 3, (231, (586, -1, -2)), 4, (writer, -2, 1))
    emit(readers, left_write, 2, (290, 1, -1), 3, (dup, 0, -2), 4, (writer, -1, -2))
    emit(mixed, left_write, 3, (290, 1, -1), 4, 0, 5, (writer, -1, 2))

    # Word duplicator, absent-writer sentinel and leaf terminals.
    miss = label(1, True)
    for d in (56, 58, miss):
        emit(d, dup, 0, (dup, -1, -2), 1, (d, -1), 2, (d, -2))
    emit(59, dup, 0, NIL, 1, NIL)
    emit(miss, 231, 0, (231, 1))
    emit(18, run, 3, (writer, -1, 0), 2, (261, 1, -1))
    read = [label(4) for _ in range(2)]
    done = [label(3) for _ in range(2)]
    for leaf in (25, 23, 22):
        emit(leaf, run, 3, (readers, -2, -1), 2, (read[leaf != 22], 0, -2, 1, -1))
    for ok in (0, 1):
        emit(59, read[ok], 1, (done[ok], 0, 2, 3))
        for d in (56, 58):
            emit(d, done[ok], 0, (done[ok], 1, (d if ok else 58, 2), 3))
        emit(miss, done[ok], 0, (done[0], 1, 2, 3))
        emit(59, done[ok], (41, (18, 0, (56 if ok else 58, 1))), 2)
    emit(readers, root, 0, 2, 1, 3)
    emit(mixed, root, 0, 3, 2, (231, (586, 1, 4)))
    emit(writer, root, 2, (231, (586, -1, (586, 0, 3))), 1, (231, -1))

    # Consume addresses in blocks. An invalid query still consumes its
    # entire address and returns a zero value of the correct length.
    assert 2 <= block <= 12
    prior = None
    for i in range(block):
        req = [label(4) for _ in range(2)]
        mark = 58 if i == 0 else label(1, True)
        if i:
            emit(mark, dup, 0, (dup, -1, -2), 1, (mark, -1), 2, (mark, -2))
            emit(mark, 261, 0, (261, 1, 2))
        for ok in (0, 1):
            if i == 0 or i == block - 1:
                emit(mark, read[ok], 1, (req[ok], 0, 2, 3, 4))
            for d in (56, 58):
                compare = label(4)
                emit(d, req[ok], 2, (compare, 0, 1, 3, 4))
                for src in (56, 58, miss):
                    follow = ok and src == d
                    z = (miss, 0) if src == miss else 0
                    if prior:
                        emit(src, compare, 1, (prior[follow], 2, z, 3, 4))
                    else:
                        emit(src, compare, 2, (read[follow], 1, z, 3, 4))
        prior = req

    # Enter the address phase through the 71/272 exit. Other uses
    # of 71/404 include unrelated protocols and must stay separate.
    start = label(4)
    gate = label(2)
    for (x, y), row in list(rules.items()):
        if y == 404:
            rules[x, gate] = dict(row, pair=[x, gate])
    emit(71, 272, 1, (gate, 0, 2))
    partial = label(4)
    emit(71, gate, 0, (partial, 1, NIL, NIL, 2))
    states = [start, partial] + [label(4) for _ in range(block - 2)]
    for i, st in enumerate(states):
        emit(71, st, 0, (states[(i + 1) % block], 1, (mark, 2) if i + 1 == block else 2, 3, 4))
        for digit, n in ((63, 1), (919, 3)):
            emit(digit, st, 0, (start, 1, zeros(i, 2), zeros(n, 3), 4))
        emit(64, st, 0, (run, zeros(i, 1), (root, (miss, 2), 3)))
    # A datum before the first address must take the ordinary path.
    # Label 919 is a packed triple. Leave two digits for the next step.
    for digit, tail in ((63, 0), (919, (63, (63, 0)))):
        for loop in (404, gate):
            emit(digit, loop, 1, (265, (571, tail, 2)))
    return dict(table, symbols=tags, rules=list(rules.values()), rule_count=len(rules))
