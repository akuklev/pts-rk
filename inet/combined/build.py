"""Generate and validate the experimental combined serial table. Python 3.10+."""

import argparse
import gzip
import hashlib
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
from check_dispatch import check_dispatch
from check_fanout import check_fanout
from check_joins import check_joins
from check_pipeline import check_pipeline
from check_reader import check_reader
from combine import audit, combine, interface, rename, share
from dispatch import GROUPS, classify
from fanout import fanout
from flow import possible_pairs
from pipeline import pipeline
from reader import paired
from replay import replay
from search import regroup, search
from spines import extend
from unary import blocks, specialize

sys.path.insert(0, str(HERE.parent))
from verify import check


def load(path):
    check(path)
    with gzip.open(path) as f:
        return json.load(f)


def serialize(table):
    return json.dumps(table, separators=(",", ":")).encode()


def check_stage(table, name):
    """Check all ports and the public interface of an intermediate table."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / (name + ".json")
        path.write_bytes(serialize(table))
        check(path)


def prune(table):
    keep = possible_pairs(table)
    rows = [r for r in table["rules"] if tuple(r["pair"]) in keep]
    return dict(table, rules=rows, rule_count=len(rows))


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
    source = extend(source)
    assert (len(source["symbols"]), len(source["rules"])) == (910, 9832)
    piped = pipeline(source)
    assert (len(piped["symbols"]), len(piped["rules"])) == (919, 9853)
    check_stage(piped, "pipeline")
    check_pipeline(source, piped)
    del grouped, source

    paths = blocks(piped)
    assert paths[919] == (63, 63, 63)
    specialized = specialize(piped, paths)
    assert (len(specialized["symbols"]), len(specialized["rules"])) == (927, 10500)
    replay(piped, specialized, paths)
    del piped

    full = paired(specialized)
    del specialized
    assert (len(full["symbols"]), len(full["rules"])) == (1016, 10759)
    check_stage(full, "all-pairs")
    check_joins(full)
    core = prune(full)
    assert len(core["rules"]) == 10722
    check_stage(core, "reader")
    check_reader(core)

    relay = fanout(core)
    assert (len(relay["symbols"]), len(relay["rules"])) == (1087, 10950)
    check_fanout(core, relay)
    del full, core
    trimmed = prune(relay)
    assert len(trimmed["rules"]) == 10765
    # Classification uses generation order. Validate a sorted view.
    check_stage(dict(trimmed, rules=sorted(trimmed["rules"], key=lambda r: r["pair"])), "relay")
    classified = classify(trimmed)
    assert (len(classified["symbols"]), len(classified["rules"])) == (1218, 10116)
    check_stage(classified, "classified")
    check_dispatch(trimmed, classified, GROUPS)
    classes = regroup(classified)
    assert all(classes.count(classes[i]) == 1 for i in interface(classified))
    result = rename(classified, dict(enumerate(classes)), classified["rules"])
    assert (len(result["symbols"]), len(result["rules"])) == (626, 9924)
    assert max(t["arity"] for t in result["symbols"]) == 12
    assert max(len(r["agents"]) for r in result["rules"]) == 15
    payload = serialize(result)
    digest = hashlib.sha256(payload).hexdigest()
    print("Combined table JSON SHA-256", digest)
    assert digest == "3251d16965723e14149fa800c2d4ed2e91765f071b7641ca12db27ded7d7c3fb"
    return payload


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
