"""Pack or expand a combined interaction net and verify every rule lookup."""

import argparse
from collections import defaultdict
import gzip
from itertools import product
import json
from pathlib import Path
import struct

EXPLICIT = "pts-rk-inet-v1"
PACKED = "pts-rk-product-v1"
SOURCE = Path(__file__).resolve().parent / "generated" / "combined_machine.json.gz"


def rectangles(cells, transpose=False):
    """Cover exactly the defined pairs. Each output depends on at most one axis."""
    columns = defaultdict(list)
    for x, y in cells:
        columns[x].append(y)
    domains = defaultdict(list)
    for x, ys in columns.items():
        domains[tuple(sorted(ys))].append(x)

    for ys, xs in domains.items():
        groups = defaultdict(list)
        for x in xs:
            # At a given output position, a constant row can vary with x.
            # All nonconstant rows in a group must be the same function of y.
            positions = zip(*(cells[x, y] for y in ys))
            key = tuple(None if len(set(row)) == 1 else row for row in positions)
            groups[key].append(x)
        for group in groups.values():
            yield (ys, group) if transpose else (group, ys)


def encode_block(cells, xs, ys):
    slots = []
    for i in range(len(cells[xs[0], ys[0]])):
        left = [cells[x, ys[0]][i] for x in xs]
        right = [cells[xs[0], y][i] for y in ys]
        if len(set(left)) > 1:
            slots.append([0, *left])
        elif len(set(right)) > 1:
            slots.append([1, *right])
        else:
            slots.append(left[0])
    return [xs, ys, slots]


def pack(table):
    arity = [t["arity"] for t in table["symbols"]]
    shapes = defaultdict(dict)
    for rule in table["rules"]:
        x, y = rule["pair"]
        outputs = tuple(arity[z] for z in rule["agents"])
        wiring = tuple(tuple(map(tuple, wire)) for wire in rule["wires"])
        shapes[arity[x], arity[y], outputs, wiring][x, y] = rule["agents"]

    result = dict(table, format=PACKED)
    del result["rules"]
    result["patterns"] = []
    for (_, _, _, wiring), cells in shapes.items():
        flipped = {(y, x): v for (x, y), v in cells.items()}
        cover = min(list(rectangles(cells)), list(rectangles(flipped, True)), key=len)
        blocks = [encode_block(cells, xs, ys) for xs, ys in cover]
        result["patterns"].append([wiring, blocks])
    return result


def unpack(packed):
    rules = []
    for wires, blocks in packed["patterns"]:
        for xs, ys, slots in blocks:
            for i, x in enumerate(xs):
                for j, y in enumerate(ys):
                    agents = [v if isinstance(v, int) else v[1 + (i, j)[v[0]]] for v in slots]
                    rules.append(dict(pair=[x, y], agents=agents, wires=wires))
    if len(rules) != packed["rule_count"]:
        raise ValueError("incorrect number of expanded rules")
    result = dict(packed, format=EXPLICIT)
    del result["patterns"]
    # Preserve the generator's field order as well as rule, wire and agent order.
    result["rules"] = sorted(rules, key=lambda rule: rule["pair"])
    result["rule_count"] = result.pop("rule_count")
    return result


def make_index(table):
    symbols = table["symbols"]
    pos = [i for i, t in enumerate(symbols) if t["positive"]]
    neg = [i for i, t in enumerate(symbols) if not t["positive"]]
    n = len(pos)
    if not 128 <= n <= 163 or len(symbols) > 65536 or len(table["rules"]) >= 2**14:
        raise ValueError("table dimensions do not fit the three-word index format")
    names = {symbol: i for i, symbol in enumerate(pos + neg)}
    out = bytearray(struct.pack(f"<{len(symbols)}H", *(names[i] for i in range(len(symbols)))))
    masks = defaultdict(int)
    for rule in table["rules"]:
        x, y = rule["pair"]
        if not symbols[x]["positive"] or symbols[y]["positive"]:
            raise ValueError(f"incorrect input polarities for pair {(x, y)}")
        masks[y] |= 1 << names[x]

    base = 0
    for y in neg:
        mask = masks[y]
        first = (mask & ((1 << 64) - 1)).bit_count()
        second = (mask & ((1 << 128) - 1)).bit_count()
        # Metadata above the mask holds a 14-bit offset and two prefix counts.
        meta = base | (first << 14) | (second << 21)
        out.extend((mask | (meta << n)).to_bytes(24, "little"))
        base += mask.bit_count()
    return out


def verify_index(table, data):
    """Read the serialized bytes back and compare to an independent rule map."""
    size = len(table["symbols"])
    n = sum(t["positive"] for t in table["symbols"])
    names = struct.unpack_from(f"<{size}H", data)
    rows = list(struct.iter_unpack("<QQQ", data[2 * size:]))

    def lookup(x, y):
        i, j = sorted((names[x], names[y]))
        if i >= n or j < n:
            return None
        row = rows[j - n]
        block, bit = divmod(i, 64)
        word = row[block]
        if not (word >> bit) & 1:
            return None
        meta = row[2] >> (n - 128)
        base = meta & 16383
        prefix = (0, (meta >> 14) & 127, (meta >> 21) & 255)[block]
        return base + prefix + (word & ((1 << bit) - 1)).bit_count()

    # Ordinals refer to rules sorted by negative and then positive symbol.
    pairs = sorted(tuple(rule["pair"][::-1]) for rule in table["rules"])
    expected = {}
    for i, (y, x) in enumerate(pairs):
        expected[x, y] = expected[y, x] = i
    for x, y in product(range(size), repeat=2):
        if lookup(x, y) != expected.get((x, y)):
            raise ValueError(f"incorrect rule index for pair {(x, y)}")
    print(f"Verified {size**2:,} ordered pairs including missing rules. Index bytes {len(data):,}")


def compress(obj):
    return gzip.compress(json.dumps(obj, separators=(",", ":")).encode(), compresslevel=9, mtime=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE, help="ordinary or packed .json.gz")
    parser.add_argument("--pack", type=Path, help="write packed .json.gz")
    parser.add_argument("--unpack", type=Path, help="write ordinary .json.gz")
    parser.add_argument("--index", type=Path, help="write the binary lookup index")
    args = parser.parse_args()
    paths = [p.resolve() for p in (args.source, args.pack, args.unpack, args.index) if p]
    if len(set(paths)) != len(paths):
        parser.error("use distinct paths for the source and each output")

    with gzip.open(args.source) as stream:
        table = json.load(stream)
    if table["format"] == PACKED:
        table = unpack(table)
    elif table["format"] != EXPLICIT:
        parser.error("unknown table format")

    packed = pack(table)
    payload = compress(packed)
    restored = unpack(json.loads(gzip.decompress(payload)))
    if restored != table:
        raise ValueError("expanded table differs from source")
    patterns = packed["patterns"]
    groups = sum(len(blocks) for _, blocks in patterns)
    print(f"{len(patterns):,} wiring templates, {groups:,} product rules, {len(payload):,} gzip bytes")
    print(f"Restored all {len(table['rules']):,} rules in order")
    index = make_index(restored)
    verify_index(table, index)
    if args.pack:
        args.pack.write_bytes(payload)
    if args.unpack:
        args.unpack.write_bytes(compress(restored))
    if args.index:
        args.index.write_bytes(index)


if __name__ == "__main__":
    main()
