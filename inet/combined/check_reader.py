"""Check the physical paired reader against independent word grouping.

Use the input controller, digits, wires and replacement rules before
classification and grouping. Stop at the prefix switch or a rejection.
"""

from collections import Counter
import random

SWITCH, CELL = 407, 19


class Net:
    """An explicit wiring graph with one node per agent and port 0 as output."""

    def __init__(self, table, bits):
        self.initialize(table)
        # Instantiate the literal one-ended bit chain.
        head = self.new(table.end)
        for b in reversed(bits):
            digit = self.new(table.digits[b])
            self.connect(digit + 1, head)
            head = digit
        self.install(table.reader, [0, head])

    def initialize(self, table):
        self.table = table
        self.labels = [-1]
        self.peer = [-1]
        self.free = [[] for _ in range(max(table.arity) + 1)]
        self.pairs = []
        self.live = 0

    def new(self, label):
        n = self.table.arity[label]
        if self.free[n]:
            base = self.free[n].pop()
            self.labels[base] = label
        else:
            base = len(self.labels)
            self.labels.extend([label] + [-1] * n)
            self.peer.extend([-1] * (1 + n))
        self.live += 1
        return base

    def connect(self, a, b):
        self.peer[a] = b
        self.peer[b] = a
        if self.labels[a] >= 0 and self.labels[b] >= 0:
            self.pairs.append((a, b) if self.table.positive[self.labels[a]] else (b, a))

    def install(self, graph, boundary):
        bases = [self.new(label) for label in graph["agents"]]
        for (i, k), (j, m) in graph["wires"]:
            a = boundary[k] if i < 0 else bases[i] + k
            b = boundary[m] if j < 0 else bases[j] + m
            self.connect(a, b)

    def reduce(self, limit):
        for _ in range(limit):
            if not self.pairs:
                return None
            # This reader, including the final padding pass, is sequential.
            assert len(self.pairs) == 1
            a, b = self.pairs.pop()
            if self.labels[b] == SWITCH:
                return a, b
            self.contract(a, b)
        raise AssertionError("reader exceeded step limit")

    def contract(self, a, b):
        x, y = self.labels[a], self.labels[b]
        row = self.table.rules[x, y]
        left = self.table.arity[x]
        right = self.table.arity[y]
        # Install the replacement with boundary slot i denoting the
        # current peer of the i-th consumed auxiliary. Resolve peers
        # as we go so a wire between consumed auxiliaries splices through.
        aux = list(range(a + 1, a + left + 1)) + list(range(b + 1, b + right + 1))
        bases = [self.new(label) for label in row["agents"]]
        for (i, k), (j, m) in row["wires"]:
            u = self.peer[aux[k]] if i < 0 else bases[i] + k
            v = self.peer[aux[m]] if j < 0 else bases[j] + m
            self.connect(u, v)
        self.free[left].append(a)
        self.free[right].append(b)
        self.labels[a] = self.labels[b] = -1
        self.live -= 2

    def verify(self, stop, expected):
        if expected is None:
            assert stop is None and self.live == 1
            assert self.labels[self.peer[0]] == self.table.reject
            return
        assert stop is not None, "unexpected rejection at admissible length"
        bank, switch = stop
        assert self.peer[bank] == switch and self.peer[switch] == bank
        # The output wire must reach the two untouched continuations.
        seen = bytearray(len(self.labels))

        def take(node, label):
            assert node > 0 and not seen[node] and self.labels[node] == label
            seen[node] = 1
            for k in range(1, self.table.arity[label] + 1):
                assert self.peer[self.peer[node + k]] == node + k

        take(switch, SWITCH)
        first = self.peer[switch + 1]
        take(first, 559)
        last = self.peer[first + 1]
        take(last, 560)
        assert self.peer[last + 1] == 0
        for word in expected:
            take(bank, CELL)
            digit = self.peer[bank + 1]
            for b in word:
                take(digit, self.table.digits[b])
                digit = self.peer[digit + 1]
            take(digit, self.table.end)
            bank = self.peer[bank + 2]
        take(bank, self.table.end)
        assert sum(seen) == self.live, "residual agents"


class Table:
    def __init__(self, data):
        self.arity = [s["arity"] for s in data["symbols"]]
        self.positive = [s["positive"] for s in data["symbols"]]
        self.rules = {tuple(r["pair"]): r for r in data["rules"]}
        self.reader = data["input"]["controller"]
        self.digits = data["input"]["digits"]
        self.end = data["input"]["end"]
        self.reject, = data["output"]["reject"]["agents"]
        assert self.digits == [96, 95] and self.end == 97
        assert self.reader["agents"][-2:] == [559, 560]
        assert self.arity[self.reject] == 0


def oracle(bits):
    # Enumerate admissible lengths independently of the physical counters.
    q = 0
    while True:
        e = (q + 1).bit_length()
        width = 2 * e
        if q * width >= len(bits):
            break
        q += 1
    if q * width != len(bits):
        return "reject", None
    words = [bits[i:i + width] for i in range(0, len(bits), width)]
    if any(any(word[e:]) for word in words):
        return "full", words
    pad = [0] if e % 2 == 0 else []
    return ("padded" if pad else "short"), [word[:e] + pad for word in words]


def cases():
    rng = random.Random(731880)
    for n in range(11):
        for mask in range(1 << n):
            yield [(mask >> j) & 1 for j in range(n)]
    for n in range(11, 513):
        yield rng.choices((0, 1), k=n)
    # Both sides of power-of-two transitions, chunk boundaries and
    # fallback triggered at the start, middle or end of the reversed scan.
    for q in (3, 5, 6, 7, 14, 15, 30, 31, 62, 63, 126, 127, 254, 255):
        e = (q + 1).bit_length()
        bits = []
        for _ in range(q):
            bits += rng.choices((0, 1), k=e) + [0] * e
        yield bits
        yield bits[:-1]
        yield bits + [1]
        yield [1] * len(bits)
        for word in (0, q // 2, q - 1):
            for position in range(e):
                changed = bits.copy()
                changed[2 * e * word + e + position] = 1
                yield changed

    # Exercise multiple counter chunks through 30-bit external words.
    # A high bit in the first word forces zero extension after nearly
    # every other tail has already been queued.
    for q in (511, 1023, 2047, 4095, 8191, 16383):
        e = (q + 1).bit_length()
        bits = []
        for _ in range(q):
            bits += rng.choices((0, 1), k=e) + [0] * e
        yield bits
        bits[e] = 1
        yield bits
        if q == 4095:
            yield bits[:-1]


def check_reader(data):
    table = Table(data)
    counts = Counter()
    for i, bits in enumerate(cases(), 1):
        kind, expected = oracle(bits)
        net = Net(table, bits)
        try:
            net.verify(net.reduce(12 * len(bits) + 128), expected)
        except Exception:
            print("Failure on case", i, "length", len(bits), "expected", kind)
            raise
        counts[kind] += 1
        del net
    assert counts == {"reject": 2265, "short": 12, "padded": 29, "full": 546}
    print("Physical reader checks passed", sum(counts.values()), dict(counts))
