"""Stable little-endian radix sorting on ordered trees with pruned empty branches."""

from dataclasses import dataclass


@dataclass(slots=True, eq=False)
class Leaf:
    cursor: int
    value: object


def build(leaves, start, end):
    if start == end:
        return None
    if end == start + 1:
        return leaves[start]
    middle = (start + end) // 2
    return build(leaves, start, middle), build(leaves, middle, end)


def join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def partition(tree):
    if tree is None:
        return None, None
    if isinstance(tree, Leaf):
        bit = tree.cursor & 1
        tree.cursor >>= 1
        return (None, tree) if bit else (tree, None)
    left_zero, left_one = partition(tree[0])
    right_zero, right_one = partition(tree[1])
    return join(left_zero, right_zero), join(left_one, right_one)


def leaves(tree):
    if isinstance(tree, Leaf):
        yield tree
    elif tree is not None:
        yield from leaves(tree[0])
        yield from leaves(tree[1])


def sort_records(records, fields):
    """Sort by a fixed tuple of unsigned fields, preserving ties.

    The prototype packs fields in a Python integer. The Rocq sort uses a
    private list of bits per record, consumed one cell per pass.
    """
    rows = [(fields(row), row) for row in records]
    if not rows:
        return []
    arity = len(rows[0][0])
    # Reserve room for a return address even when every key is zero.
    width = len(rows).bit_length()
    for key, _ in rows:
        if len(key) != arity or any(x < 0 for x in key):
            raise ValueError("expected a fixed tuple of unsigned fields")
        for x in key:
            width = max(width, x.bit_length())
    bank = []
    for key, row in rows:
        cursor = 0
        for x in key:
            cursor = (cursor << width) | x
        bank.append(Leaf(cursor, row))
    tree = build(bank, 0, len(bank))
    for _ in range(arity * width):
        tree = join(*partition(tree))
    return [leaf.value for leaf in leaves(tree)]
