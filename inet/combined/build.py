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
from check_dispatch import check_dispatch, unused_pairs
from check_fanout import check_fanout
from check_joins import check_joins
from check_narrow import check_narrow
from check_passes import check_entries, check_passes
from check_pipeline import check_pipeline
from check_reader import check_reader
from combine import audit, combine, interface, rename, share
from dispatch import GROUPS, TRIPLES, classify
from entry import enter
from fanout import fanout
from flow import possible_pairs
from narrow import lower
from passes import TRIPLE, ZERO, passes
from pipeline import pipeline
from reader import paired
from replay import replay
from search import regroup, search
from sites import site_pairs
from spines import extend
from unary import blocks, specialize

sys.path.insert(0, str(HERE.parent))
from verify import check
from check_traversal import ingress, responses, tests
from ordering import order, share_private
from direct_width import check_guard, check_reader_origins, guard_width
from word_blocks import pack_words
from check_blocks import check_domains, check_words
from packet_codes import check_origins, reduce_table
from queued_reader import stream_pairs
from bank_walk import optimize as optimize_bank
from check_bank_walk import check_bank_walk
from traverse import assign, traverse
from wiring import factor, replay_all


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
    boundary_masks = {}
    sites = site_pairs(union, pairs, boundary_masks=boundary_masks)
    cut = keep - {(classes[x], classes[y]) for x, y in sites}
    assert (len(sites), len(cut)) == (15994, 342)
    del initial, pairs, sites

    source = optimize(grouped, keep)
    assert (len(source["symbols"]), len(source["rules"])) == (807, 9411)
    source = extend(source)
    assert (len(source["symbols"]), len(source["rules"])) == (910, 9832)
    # Several ordinary join cases are useful as reference computations
    # even though they cannot occur in the serial machine.
    check_joins(source)
    rows = [r for r in source["rules"] if tuple(r["pair"]) not in cut]
    assert len(rows) == 9490
    source = dict(source, rules=rows, rule_count=len(rows))
    piped = pipeline(source)
    assert (len(piped["symbols"]), len(piped["rules"])) == (919, 9511)
    check_stage(piped, "pipeline")
    check_pipeline(source, piped)
    del source

    paths = blocks(piped)
    assert paths[919] == (63, 63, 63) and paths[926] == (96, 96, 96)
    specialized = specialize(piped, paths)
    assert (len(specialized["symbols"]), len(specialized["rules"])) == (927, 10157)
    replay(piped, specialized, paths)
    del piped

    full = paired(specialized)
    del specialized
    assert (len(full["symbols"]), len(full["rules"])) == (1016, 10416)
    check_stage(full, "all-pairs")
    core = prune(full)
    assert len(core["rules"]) == 10379
    check_stage(core, "reader")
    check_reader(core)

    relay = fanout(core)
    assert (len(relay["symbols"]), len(relay["rules"])) == (1087, 10607)
    check_fanout(core, relay)
    del full, core
    trimmed = prune(relay)
    assert len(trimmed["rules"]) == 10422
    # The relay keeps generation order. Validate a sorted view.
    check_stage(dict(trimmed, rules=sorted(trimmed["rules"], key=lambda r: r["pair"])), "relay")
    check_entries(union, classes, grouped, trimmed)
    original_classes = classes
    del grouped

    buffered = passes(trimmed)
    assert (len(buffered["symbols"]), len(buffered["rules"])) == (1146, 10788)
    check_stage(buffered, "buffered")
    check_passes(trimmed, buffered)
    del trimmed

    extra = {1146: (ZERO,) * TRIPLE}
    paths.update(extra)
    for i, digit in TRIPLES.items():
        assert paths[i] == (digit,) * 3
    partition = specialize(buffered, extra)
    assert (len(partition["symbols"]), len(partition["rules"])) == (1147, 11122)
    check_stage(partition, "partition")
    replay(buffered, partition, extra)
    del buffered

    classified = classify(partition)
    assert (len(classified["symbols"]), len(classified["rules"])) == (1254, 10028)
    check_stage(classified, "classified")
    hosts = check_dispatch(partition, classified, GROUPS, TRIPLES, paths)
    active = site_pairs(partition, possible_pairs(partition))
    assert len(active) == 11074
    classes = regroup(classified)
    assert all(classes.count(classes[i]) == 1 for i in interface(classified))
    grouped = rename(classified, dict(enumerate(classes)), classified["rules"])
    assert (len(grouped["symbols"]), len(grouped["rules"])) == (604, 9822)
    check_stage(grouped, "grouped")
    unused = unused_pairs(classified, hosts, active, classes)
    assert len(unused) == 40
    ingress(union, [classes[i] for i in original_classes], boundary_masks)
    check_reader_origins(classified, classes)
    check_domains(union, partition, classes, original_classes)
    del partition, boundary_masks

    narrow = lower(grouped)
    check_stage(narrow, "narrow")
    check_narrow(grouped, narrow)
    entered = enter(narrow)
    assert (len(entered["symbols"]), len(entered["rules"])) == (608, 9983)
    assert hashlib.sha256(serialize(entered)).hexdigest() == (
        "fbff4652cbcdbdeb16b55da5566a884c4ca27852b3253086a7b7ce5778b437d5"
    )
    wired = factor(entered, unused)
    assert len(replay_all(entered, wired)) == 35
    rows = [r for r in wired["rules"] if tuple(r["pair"]) not in unused]
    assert len(rows) == 9959
    source = dict(wired, rules=rows, rule_count=len(rows))
    check_stage(source, "bounded")
    parallel = traverse(source)
    responses(parallel)
    tests(source, parallel)
    shared = assign(parallel)
    check_stage(shared, "parallel")
    assert (len(shared["symbols"]), len(shared["rules"])) == (609, 9997)

    guarded = guard_width(shared)
    check_stage(guarded, "guarded")
    check_guard(shared, guarded)
    packed = pack_words(guarded)
    assert (len(packed["symbols"]), len(packed["rules"])) == (656, 10393)
    check_stage(packed, "packed")
    check_words(guarded, packed)
    check_origins(classified, classes, packed)
    coded = reduce_table(packed)
    check_stage(coded, "coded")
    queued = stream_pairs(coded, classes, classified)
    assert (len(queued["symbols"]), len(queued["rules"])) == (664, 9939)
    check_stage(queued, "queued")
    bank = optimize_bank(queued, union, classified, original_classes, classes)
    assert (len(bank["symbols"]), len(bank["rules"])) == (689, 9944)
    check_stage(bank, "bank")
    check_bank_walk(queued, bank)
    result = order(share_private(bank, len(shared["symbols"])))
    assert (len(result["symbols"]), len(result["rules"])) == (609, 9944)
    assert max(t["arity"] for t in result["symbols"]) == 8
    assert max(len(r["agents"]) for r in result["rules"]) == 8
    assert max(len(r["wires"]) for r in result["rules"]) == 19
    assert all(list(r) == ["pair", "agents", "wires"] for r in result["rules"])
    payload = serialize(result)
    digest = hashlib.sha256(payload).hexdigest()
    print("Combined table JSON SHA-256", digest)
    assert digest == "7507062f90d2ce2b7e60e2b250132637e4a7d243b0396d7a35d4966b62d0cf13"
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
