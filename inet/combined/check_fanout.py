"""Finite comparison of normal forms on synthesized lookup trees."""

import random

from check_reader import Table, Net


class Lookup(Net):
    def __init__(self, table, tree, ops):
        self.initialize(table)

        def build(term):
            if term == -1:
                return 0
            x, *fields = term
            assert len(fields) == table.arity[x]
            a = self.new(x)
            for i, sub in enumerate(fields, 1):
                self.connect(a + i, build(sub))
            return a

        self.connect(build((71, tree)), build((272, ops, -1)))

    def normalize(self):
        for _ in range(50000):
            if not self.pairs:
                break
            self.contract(*self.pairs.pop())
        seen = set()

        def value(t):
            assert t not in seen and self.labels[t] >= 0
            seen.add(t)
            x = self.labels[t]
            return (x,) + tuple(value(self.peer[t + i + 1]) for i in range(self.table.arity[x]))

        result = value(self.peer[0])
        assert len(seen) == self.live and not self.pairs
        return result


def chain(xs, tail=59):
    t = (tail,)
    for x in reversed(xs):
        t = (x, t)
    return t


def check_fanout(source, target, n=500):
    old, new = Table(source), Table(target)
    r = random.Random(349813)
    for i in range(n):
        address = r.randrange(1, 21)
        datum = r.randrange(1, 30)
        value = [r.choice((56, 58)) for _ in range(address)]

        def tree(k):
            if k > 1:
                h = r.randrange(1, k)
                return (24, tree(h), tree(k - h))
            write = r.randrange(2)
            match = r.randrange(2)
            key = value if match else r.choices((56, 58), k=address)
            xs = key + r.choices((56, 58), k=datum if write else 8)
            return (18 if write else 25, chain(xs), (59,))

        t = tree(r.randrange(1, 14))
        ops = chain([71] * address + [919] * (datum // 3) + [63] * (datum % 3), 64)
        x = Lookup(old, t, ops).normalize()
        y = Lookup(new, t, ops).normalize()
        assert x == y, (i, t, ops, x, y)
    print(n, 'lookup normal forms matched, no residual agents')
