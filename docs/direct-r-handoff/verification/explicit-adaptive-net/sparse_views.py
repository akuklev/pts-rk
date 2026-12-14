"""Deterministic whole-rope equality over projected product bodies and raw domains.

The implementation uses sorting and ordered dictionaries; exact names are never hashes.
Terms arrive as framed prefix token arrays. Arguments are spans of a common input bank.
"""

from bisect import bisect_left, bisect_right
from itertools import groupby

from radix import sort_records

MARK, PAD, APP, LAM, PROD = 0, 1, 5, 6, 7


def ceiling_power(n):
    return 1 << (max(n, 1) - 1).bit_length()


def ranks(keys):
    """Canonical integer classes of an arbitrary sequence of comparable keys."""
    out = [None] * len(keys)
    last, number = None, 0
    for i in sort_records(range(len(keys)), keys.__getitem__):
        if keys[i] != last:
            number += 1
            last = keys[i]
        out[i] = number
    return out


class Directory:
    def __init__(self, sorted_keys=(), values=()):
        self.keys = sorted_keys
        self.values = values

    def get(self, key, fallback=None):
        i = bisect_left(self.keys, key)
        if i < len(self.keys) and self.keys[i] == key:
            return self.values[i]
        return fallback


def next_baseline(previous, pad, half):
    n = len(previous)
    return [(x, previous[i+half] if i+half < n else pad)
            for i, x in enumerate(previous)]


class LiteralNames:
    """Exact keys for arbitrary nonempty intervals in one literal text bank."""
    def __init__(self, tokens, width):
        self.levels = [list(tokens)]
        pad, half = PAD, 1
        while half < width:
            nxt = ranks(next_baseline(self.levels[-1], pad, half) + [(pad, pad)])
            self.levels.append(nxt[:-1])
            pad = nxt[-1]
            half *= 2

    def key(self, start, length):
        if length < 1 or start < 0 or start + length > len(self.levels[0]):
            raise ValueError("term interval outside the literal bank")
        level = length.bit_length() - 1
        names = self.levels[level]
        return length, names[start], names[start + length - (1 << level)]


def endpoints(tokens):
    ends = [0] * len(tokens)
    for i in reversed(range(len(tokens))):
        if tokens[i] in (APP, LAM, PROD):
            if i + 1 >= len(ends) or ends[i + 1] >= len(ends):
                raise ValueError("incomplete binary node")
            ends[i] = ends[ends[i + 1]]
        else:
            ends[i] = i + 1
    if not ends or ends[0] != len(tokens):
        raise ValueError("invalid prefix tree")
    return ends


class Rope:
    """A piece holds its output start and an input address, or None for padding."""
    def __init__(self, slices, width):
        self.starts, self.bases = [], []
        size = 0
        for base, length in slices:
            if length:
                self.starts.append(size)
                self.bases.append(base)
                size += length
        self.length = size
        assert 0 < size <= width
        if size < width:
            self.starts.append(size)
            self.bases.append(None)
        self.width = width

    def alias(self, start, span):
        i = bisect_right(self.starts, start) - 1
        end = self.starts[i+1] if i+1 < len(self.starts) else self.width
        assert 0 <= i and start+span <= end
        base = self.bases[i]
        return None if base is None else base+start-self.starts[i]


def name_ropes(base, ropes, width):
    """At each depth, jointly rank the literal windows and seam-crossing blocks."""
    baseline, pad, half, crossing = base, PAD, 1, Directory()
    seam_count = sum(len(v.starts)-1 for v in ropes)
    mixed_counts = []

    def child(view, start):
        mixed = crossing.get((view, start))
        if mixed is not None:
            return mixed
        at = ropes[view].alias(start, half)
        return pad if at is None else baseline[at]

    while half < width:
        span = 2*half
        candidates = sort_records(((i, (seam//span)*span)
                            for i, rope in enumerate(ropes)
                            for seam in rope.starts[1:] if seam % span), lambda row: row)
        sites = [key for key, _ in groupby(candidates)]
        assert len(sites) <= seam_count
        pairs = next_baseline(baseline, pad, half) + [(pad, pad)]
        pairs.extend((child(i, start), child(i, start+half)) for i, start in sites)
        classes = ranks(pairs)
        baseline = classes[:len(base)]
        pad = classes[len(base)]
        crossing = Directory(sites, classes[len(base)+1:])
        half = span
        mixed_counts.append(len(sites))

    return [(v.length, child(i, 0)) for i, v in enumerate(ropes)], mixed_counts


class ContractedViews:
    """All actually occurring substitutions for every catalog operand, and identities."""
    def __init__(self, operands, argument_bank):
        starts, base = [], []
        for tokens in operands:
            starts.append(len(base))
            base.extend(tokens)
        self.argument_offset = len(base)
        whole = base + list(argument_bank)
        self.width = ceiling_power(len(whole))
        self.names = LiteralNames(whole, self.width)
        marker_address = len(base)
        base.append(MARK)
        self.ropes, self.identity, self.groups = [], [], []
        for start, tokens in zip(starts, operands):
            self.identity.append(len(self.ropes))
            self.ropes.append(Rope([(start, len(tokens))], self.width))
            markers = [0]
            for token in tokens:
                markers.append(markers[-1] + (token == MARK))
            occurrences = sort_records(((self.names.key(start+i, end-i), i)
                                 for i, end in enumerate(endpoints(tokens))
                                 if markers[end] == markers[i]),
                                       lambda row: row[0])
            keys, ids = [], []
            for key, group in groupby(occurrences, key=lambda x: x[0]):
                size = key[0]
                pieces = []
                rest = 0
                for _, pos in group:
                    assert pos >= rest
                    pieces.append((start+rest, pos-rest))
                    pieces.append((marker_address, 1))
                    rest = pos+size
                pieces.append((start+rest, len(tokens)-rest))
                keys.append(key)
                ids.append(len(self.ropes))
                self.ropes.append(Rope(pieces, self.width))
            self.groups.append(Directory(keys, ids))
        self.results, mixed = name_ropes(base, self.ropes, self.width)
        cells = sum(map(len, operands))
        pieces = sum(len(v.starts) for v in self.ropes)
        assert len(self.ropes) <= len(operands)+cells
        assert pieces <= 4*cells+2*len(operands)
        self.stats = dict(operand_count=len(operands), operand_cells=cells,
                          argument_bank_cells=len(argument_bank), views=len(self.ropes),
                          piece_count=pieces, symbolic_width=self.width,
                          mixed_per_level=mixed, max_per_level=max(mixed, default=0))

    def argument_key(self, pos, size):
        if pos < 0:
            raise ValueError("term interval precedes the argument bank")
        return self.names.key(self.argument_offset+pos, size)

    def view_id(self, operand, key):
        return self.groups[operand].get(key, self.identity[operand])

    def name(self, operand, key):
        return self.results[self.view_id(operand, key)]

    def identity_name(self, operand):
        return self.results[self.identity[operand]]
