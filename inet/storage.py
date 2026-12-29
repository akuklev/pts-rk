"""Pack or expand a combined interaction net and verify every rule lookup."""

import argparse
from collections import defaultdict
import gzip
from itertools import accumulate, islice, product
import json
from pathlib import Path
import struct
import sys
import zlib

if __name__ == "__main__":
    sys.dont_write_bytecode = True
if __package__:
    from .verify import check_table
else:
    from verify import check_table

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
            if not xs or not ys or len(rules) + len(xs) * len(ys) > packed["rule_count"]:
                raise ValueError("invalid product dimensions")
            for slot in slots:
                if isinstance(slot, list):
                    if not slot or slot[0] not in (0, 1) or len(slot) != 1 + len((xs, ys)[slot[0]]):
                        raise ValueError("invalid output selector")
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


COLUMNS = "pts-rk-product-columns-v1"
# Boundary slots first, then 15 replacement agents with ports 0 through 12.
PORTS = [[-1, p] for p in range(24)] + [list(divmod(i, 13)) for i in range(15 * 13)]
PORT_CODE = {tuple(port): i for i, port in enumerate(PORTS)}


def pack_columns(packed):
    """Compress product rules by keeping fields of like kind together."""
    columns = [[] for _ in range(10)]
    edges, graph, blocks, nx, ny, nz, flags, left, right, labels = columns
    for wires, rectangles in packed["patterns"]:
        edges.append(len(wires))
        for wire in wires:
            for endpoint in wire:
                port = tuple(endpoint)
                if port not in PORT_CODE:
                    raise ValueError(f"unencodable endpoint {port}")
                graph.append(PORT_CODE[port])
        blocks.append(len(rectangles))
        for xs, ys, slots in rectangles:
            nx.append(len(xs))
            ny.append(len(ys))
            nz.append(len(slots))
            left.extend(xs)
            right.extend(ys)
            for slot in slots:
                if isinstance(slot, int):
                    flags.append(0)
                    labels.append(slot)
                else:
                    flags.append(slot[0] + 1)
                    labels.extend(slot[1:])

    header = {k: v for k, v in packed.items() if k != "patterns"}
    header["format"] = COLUMNS
    body = bytearray(json.dumps(header, separators=(",", ":")).encode() + b"\n")
    for i, column in enumerate(columns):
        body.extend(struct.pack("<I", len(column)))
        if i < 7:
            body.extend(bytes(column))
        else:
            body.extend(v & 255 for v in column)
            body.extend(v >> 8 for v in column)
    return gzip.compress(body, compresslevel=9, mtime=0)


def read_columns(data):
    """Read ten counted columns. The three label columns have two byte planes."""
    offset = 0
    for i in range(10):
        if len(data) - offset < 4:
            raise ValueError("missing column length")
        count, = struct.unpack_from("<I", data, offset)
        offset += 4
        end = offset + count * (1 if i < 7 else 2)
        if end > len(data):
            raise ValueError("truncated column")
        values = data[offset:offset + count]
        if i >= 7:
            high = data[offset + count:end]
            values = [a + 256 * b for a, b in zip(values, high)]
        yield iter(values)
        offset = end
    if offset != len(data):
        raise ValueError("trailing column data")


def take(column, n):
    result = list(islice(column, n))
    if len(result) != n:
        raise ValueError("missing column values")
    return result


def unpack_columns(header, data):
    """Read a decompressed column file and recover ordinary product blocks."""
    columns = list(read_columns(data))
    edges, graph, blocks, nx, ny, nz, flags, left, right, labels = columns
    patterns = []
    try:
        for n in edges:
            wires = [[PORTS[next(graph)], PORTS[next(graph)]] for _ in range(n)]
            rectangles = []
            count = next(blocks)
            if not count:
                raise ValueError("empty product template")
            for _ in range(count):
                xs = take(left, next(nx))
                ys = take(right, next(ny))
                slots = []
                outputs = next(nz)
                if outputs > 15:
                    raise ValueError("too many replacement agents")
                for _ in range(outputs):
                    flag = next(flags)
                    if flag == 0:
                        slots.append(next(labels))
                    elif flag in (1, 2):
                        length = len(xs) if flag == 1 else len(ys)
                        slots.append([flag - 1, *take(labels, length)])
                    else:
                        raise ValueError("bad output selector")
                rectangles.append([xs, ys, slots])
            patterns.append([wires, rectangles])
    except (StopIteration, IndexError) as error:
        raise ValueError("truncated or invalid product columns") from error
    if any(next(column, None) is not None for column in columns):
        raise ValueError("unused column values")
    return dict(header, format=PACKED, patterns=patterns)


def decode(payload):
    """Read explicit JSON, product JSON or a product header with binary columns."""
    plain = gzip.decompress(payload)
    header, separator, body = plain.partition(b"\n")
    if separator and COLUMNS.encode() in header:
        packed = json.loads(header)
        if packed["format"] != COLUMNS or "patterns" in packed or "rules" in packed:
            raise ValueError("invalid column header")
        if not 0 < packed["rule_count"] <= 65535 or len(packed["symbols"]) > 65536:
            raise ValueError("invalid column dimensions")
        if any(not 0 <= t["arity"] <= 12 for t in packed["symbols"]):
            raise ValueError("unsupported column arity")
        return unpack(unpack_columns(packed, body))
    table = json.loads(plain)
    if table["format"] == PACKED:
        return unpack(table)
    if table["format"] != EXPLICIT:
        raise ValueError("unknown table format")
    return table


# (column, 0) for a positive symbol, (number of columns + mask ID, base)
# for a negative symbol. The bitmaps follow the directory in mask ID order.
ENTRY = struct.Struct("<HH")


def make_index(table):
    symbols = table["symbols"]
    pos = [i for i, t in enumerate(symbols) if t["positive"]]
    neg = [i for i, t in enumerate(symbols) if not t["positive"]]
    n = len(pos)
    if not n or len(symbols) > 65536 or len(table["rules"]) >= 65536:
        raise ValueError("table dimensions do not fit the index format")
    columns = {symbol: i for i, symbol in enumerate(pos)}
    masks = defaultdict(int)
    for rule in table["rules"]:
        x, y = rule["pair"]
        if x not in columns or not 0 <= y < len(symbols) or y in columns:
            raise ValueError(f"incorrect input polarities for pair {(x, y)}")
        masks[y] |= 1 << columns[x]

    directory = bytearray(ENTRY.size * len(symbols))
    for symbol, column in columns.items():
        ENTRY.pack_into(directory, symbol * ENTRY.size, column, 0)

    # Equal domains use the same bitmap, even if all their rules differ.
    pool = {}
    base = 0
    for y in neg:
        mask = masks[y]
        mask_id = pool.setdefault(mask, len(pool))
        ENTRY.pack_into(directory, y * ENTRY.size, n + mask_id, base)
        base += mask.bit_count()
    if base != len(table["rules"]):
        raise ValueError("duplicate rule pair")

    width = (n + 7) // 8
    bitmaps = b"".join(mask.to_bytes(width, "little") for mask in pool)
    return directory + bitmaps


# Fixed for the combined table. test_storage.py reproduces the minimum-cost split.
WIDTHS = (3, 3, 2, 3, 7, 3, 3)
# The number of positive symbols identifies the layout without a file header.
STRIPE_WIDTHS = {24: WIDTHS, 25: (3, 3, 2, 3, 6, 4, 2, 2)}


def stripe_shape(table):
    signs = [symbol["positive"] for symbol in table["symbols"]]
    n = sum(signs)
    widths = STRIPE_WIDTHS.get((n + 7) // 8)
    if widths is None or not n < len(signs) <= 65536:
        raise ValueError("striped index requires negative rows and 24- or 25-byte bitmaps")
    return signs, n, widths


def pack_masks(masks, layout):
    data = bytearray()
    for stripe in zip(*layout.iter_unpack(masks)):
        pool = {}
        ids = bytes(pool.setdefault(piece, len(pool)) for piece in stripe)
        data.append(len(pool) - 1)
        data.extend(b"".join(pool))
        data.extend(ids)
    return data


def pack_stripes(table, index):
    """Keep only the bitmap IDs of negative symbols. Store the bitmaps by stripe."""
    signs, n, widths = stripe_shape(table)
    layout = struct.Struct("".join(f"{w}s" for w in widths))
    start = len(signs) * ENTRY.size
    if len(index) < start:
        raise ValueError("truncated directory")
    ids = [key - n for key, _ in ENTRY.iter_unpack(index[:start]) if key >= n]
    if len(ids) != len(signs) - n or len(index) != start + (max(ids) + 1) * layout.size:
        raise ValueError("invalid bitmap directory or length")
    # IDs follow first occurrence, so the first 256 rows each need one byte.
    data = bytearray(ids[:256])
    rest = ids[256:]
    data.extend(struct.pack(f"<{len(rest)}H", *rest))
    data.extend(pack_masks(index[start:], layout))
    return bytes(data)


def unpack_stripes(table, data):
    signs, n, widths = stripe_shape(table)
    rows = len(signs) - n
    first = min(rows, 256)
    pos = 2 * rows - first
    if len(data) < pos:
        raise ValueError("truncated bitmap directory")
    ids = [*data[:first], *struct.unpack(f"<{rows - first}H", data[first:pos])]
    count = 0
    for ident in ids:
        if ident > count:
            raise ValueError("bitmap IDs out of order")
        if ident == count:
            count += 1

    stripes = []
    for width in widths:
        if pos == len(data):
            raise ValueError("missing stripe")
        end = pos + 1 + width * (data[pos] + 1)
        if end + count > len(data):
            raise ValueError("truncated stripe")
        pool = [data[i:i + width] for i in range(pos + 1, end, width)]
        stripes.append(map(pool.__getitem__, data[end:end + count]))
        pos = end + count
    if pos != len(data):
        raise ValueError("trailing stripe data")
    try:
        masks = list(map(b"".join, zip(*stripes)))
    except IndexError as error:
        raise ValueError("invalid stripe ID") from error

    # Offsets count all preceding rows, including repetitions of a bitmap.
    bits = [int.from_bytes(mask, "little") for mask in masks]
    if max(bits).bit_length() > n:
        raise ValueError("nonzero bitmap padding")
    sizes = [mask.bit_count() for mask in bits]
    bases = list(accumulate(map(sizes.__getitem__, ids), initial=0))
    if bases[-1] >= 65536:
        raise ValueError("too many rules for the index")
    positive = (ENTRY.pack(i, 0) for i in range(n))
    negative = (ENTRY.pack(n + i, b) for i, b in zip(ids, bases))
    directory = b"".join(next(positive if sign else negative) for sign in signs)
    return directory + b"".join(masks)


def check_stripes(table, index, data):
    """Verify a supplied file against the index computed from the rules."""
    start = ENTRY.size * len(table["symbols"])
    # The original unversioned file carried the full directory. Recognize it
    # only by an exact match to the canonical encoding of this table.
    if data.startswith(index[:start]) and stripe_shape(table)[2] == STRIPE_WIDTHS[25]:
        legacy = index[:start] + pack_masks(index[start:], struct.Struct("5s" * 5))
        if data == legacy:
            return
    if unpack_stripes(table, data) != index:
        raise ValueError("striped file does not describe the supplied table")


def verify_index(table, data):
    """Read the serialized bytes back and compare to an independent rule map."""
    size = len(table["symbols"])
    n = sum(t["positive"] for t in table["symbols"])
    start = ENTRY.size * size
    width = (n + 7) // 8
    if not width or len(data) < start or (len(data) - start) % width:
        raise ValueError("invalid index length")
    directory = list(ENTRY.iter_unpack(data[:start]))
    masks = [
        int.from_bytes(data[i:i + width], "little")
        for i in range(start, len(data), width)
    ]
    if any(key >= n + len(masks) for key, _ in directory):
        raise ValueError("invalid mask ID")

    def lookup(x, y):
        (column, _), (row, base) = sorted((directory[x], directory[y]))
        if column >= n or row < n:
            return None
        mask = masks[row - n]
        bit = 1 << column
        if not mask & bit:
            return None
        return base + (mask & (bit - 1)).bit_count()

    # Ordinals refer to rules sorted by negative and then positive symbol.
    pairs = sorted(tuple(rule["pair"][::-1]) for rule in table["rules"])
    expected = {}
    for i, (y, x) in enumerate(pairs):
        expected[x, y] = expected[y, x] = i
    for x, y in product(range(size), repeat=2):
        if lookup(x, y) != expected.get((x, y)):
            raise ValueError(f"incorrect rule index for pair {(x, y)}")
    print(f"Verified {size**2:,} ordered pairs including missing rules")
    print(f"{len(masks):,} distinct masks, {len(data):,} index bytes")


def compress(obj):
    return gzip.compress(json.dumps(obj, separators=(",", ":")).encode(), compresslevel=9, mtime=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE, help="ordinary or packed table")
    parser.add_argument("--pack", type=Path, help="write packed .json.gz")
    parser.add_argument("--columns", type=Path, help="write columnar products .bin.gz")
    parser.add_argument("--unpack", type=Path, help="write ordinary .json.gz")
    parser.add_argument("--index", type=Path, help="write the binary lookup index")
    parser.add_argument("--stripes", type=Path, help="write the striped lookup index")
    parser.add_argument("--check-stripes", type=Path, help="check a striped file against the source")
    args = parser.parse_args()
    paths = [p.resolve() for p in vars(args).values() if p]
    if len(set(paths)) != len(paths):
        parser.error("use distinct paths for the source and each output")

    try:
        table = decode(args.source.read_bytes())
        check_table(table)
        packed = pack(table)
        payload = compress(packed)
        restored = decode(payload)
        if restored != table:
            raise ValueError("expanded table differs from source")
        patterns = packed["patterns"]
        groups = sum(len(blocks) for _, blocks in patterns)
        print(f"{len(patterns):,} wiring templates, {groups:,} product rules, {len(payload):,} gzip bytes")
        print(f"Restored all {len(table['rules']):,} rules in order")

        # Keep the original file options usable on other table dimensions.
        outputs = []
        if args.pack:
            outputs.append((args.pack, payload))
        if args.columns or args.source == SOURCE:
            columns = pack_columns(packed)
            if decode(columns) != table:
                raise ValueError("columnar expansion differs from source")
            print(f"{len(columns):,} columnar gzip bytes")
            if args.columns:
                outputs.append((args.columns, columns))

        index = make_index(restored)
        if args.stripes or args.check_stripes or args.source == SOURCE:
            stripes = pack_stripes(table, index)
            if unpack_stripes(table, stripes) != index:
                raise ValueError("striped expansion differs from index")
            if args.check_stripes:
                check_stripes(table, index, args.check_stripes.read_bytes())
            print(f"{len(stripes):,} striped index bytes")
            if args.stripes:
                outputs.append((args.stripes, stripes))
        verify_index(table, index)
        if args.index:
            outputs.append((args.index, index))
        if args.unpack:
            outputs.append((args.unpack, compress(restored)))
        for path, data in outputs:
            path.write_bytes(data)
    except (ValueError, KeyError, TypeError, IndexError, OSError, EOFError, zlib.error) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
