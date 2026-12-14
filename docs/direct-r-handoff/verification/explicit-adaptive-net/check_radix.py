"""Exercise the paper's pruned ordered-tree pass, including identity and height."""

from itertools import product
from random import Random

from radix import Leaf, build, join, leaves, partition


def height(tree):
    if tree is None or isinstance(tree, Leaf):
        return 0
    assert all(child is not None for child in tree)
    return 1 + max(height(tree[0]), height(tree[1]))


def check(keys, width):
    inputs = [Leaf(k, k) for k in keys]
    tree = build(inputs, 0, len(inputs))
    for level in range(width):
        before = height(tree)
        zero, one = partition(tree)
        assert max(height(zero), height(one)) <= before
        tree = join(zero, one)
        mask = (1 << (level + 1)) - 1
        # Leaf equality is object identity, so equal keys also test stability.
        assert list(leaves(tree)) == sorted(inputs, key=lambda x: x.value & mask)
    assert all(leaf.cursor == 0 for leaf in inputs)
    return width


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    arrays = passes = 0
    for length in range(8):
        for keys in product(range(4), repeat=length):
            passes += check(keys, 2)
            arrays += 1
    rng = Random(9348)
    for length in (15, 16, 17, 127, 256, 511, 1024, 4097):
        width = length.bit_length()
        values = [rng.randrange(1 << width) for _ in range(length)]
        for keys in (values, sorted(values), sorted(values, reverse=True),
                     [0] * length, [i % 2 for i in range(length)]):
            passes += check(keys, width)
            arrays += 1
    print(f"{arrays} input arrays and {passes} stable radix passes passed.")


if __name__ == "__main__":
    main()
