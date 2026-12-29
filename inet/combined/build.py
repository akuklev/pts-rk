"""Generate and validate the experimental combined serial table. Python 3.10+."""

import argparse
import gzip
import json
from pathlib import Path
import sys
import tempfile

# Leave no caches in the source tree. Refuse to skip invariant checks under -O.
sys.dont_write_bytecode = True
if not __debug__:
    raise SystemExit("Run without -O so that all verification checks execute.")

HERE = Path(__file__).resolve().parent
TABLES = HERE.parent / "generated"
OUTPUT = TABLES / "combined_machine.json.gz"

from adaptive import optimize
from combine import audit, combine, interface, rename, share
from flow import possible_pairs
from replay import replay
from search import regroup, search
from unary import blocks, specialize

sys.path.insert(0, str(HERE.parent))
from verify import check


def load(path):
    check(path)
    with gzip.open(path) as f:
        return json.load(f)


def build(args):
    initial = load(args.initial)
    audit(initial, load(TABLES / "compact_machine.json.gz"))
    union, origins, boundary = combine(initial, load(TABLES / "tree_machine.json.gz"))
    assert (len(union["symbols"]), len(union["rules"])) == (7484, 19928)
    classes = list(map(int, (HERE / "classes.txt").read_text().split()))
    if args.search:
        assert search(union, origins, boundary) == classes, "grouping search differs"
        print(f"Reproduced all {len(classes)} class assignments")
    grouped = share(union, classes)
    # Analyze the union before grouping. Shared labels alone would
    # allow more combinations of unrelated ports to appear possible.
    pairs = possible_pairs(union)
    keep = {(classes[x], classes[y]) for x, y in pairs}
    assert (len(pairs), len(keep)) == (16881, 9226)
    del initial, union, pairs

    source = optimize(grouped, keep)
    assert (len(source["symbols"]), len(source["rules"])) == (807, 9411)
    paths = blocks(source)
    specialized = specialize(source, paths)
    assert (len(specialized["symbols"]), len(specialized["rules"])) == (833, 10020)
    replay(source, specialized, paths)
    keep = possible_pairs(specialized)
    rows = [r for r in specialized["rules"] if tuple(r["pair"]) in keep]
    trimmed = dict(specialized, rules=rows, rule_count=len(rows))
    assert len(rows) == 9994
    classes = regroup(trimmed)
    assert all(classes.count(classes[i]) == 1 for i in interface(trimmed))
    result = rename(trimmed, dict(enumerate(classes)), rows)
    assert (len(result["symbols"]), len(result["rules"])) == (760, 9994)
    assert max(t["arity"] for t in result["symbols"]) <= 12
    assert max(len(r["agents"]) for r in result["rules"]) <= 15
    return json.dumps(result, separators=(",", ":")).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare instead of writing")
    parser.add_argument("--search", action="store_true", help="recompute the grouping proposal")
    parser.add_argument("--initial", type=Path, default=HERE / "initial.json.gz",
                        help="finer compact export before final grouping")
    args = parser.parse_args()
    payload = build(args)
    # Retain an equivalent gzip stream even when the compressor or headers differ.
    if OUTPUT.exists() and gzip.decompress(OUTPUT.read_bytes()) == payload:
        check(OUTPUT)
        print("Combined table matches the generated JSON byte for byte")
        return
    if args.check:
        raise SystemExit(f"{OUTPUT} is missing or differs from the generated table")
    with tempfile.TemporaryDirectory(dir=OUTPUT.parent) as tmp:
        candidate = Path(tmp) / OUTPUT.name
        candidate.write_bytes(gzip.compress(payload, compresslevel=9, mtime=0))
        check(candidate)
        candidate.replace(OUTPUT)


if __name__ == "__main__":
    main()
