"""Check the literal constructor table and census in one topological pass."""
import hashlib
import json
from pathlib import Path
import sys

size = Path(__file__).resolve().parents[2] / "size"
sys.path.insert(0, str(size / "replay"))
import count as census

counts = json.loads((size / "counts.json").read_text())["counts"]
arity = dict(var=0, fn0=0, fn1=1, fn2=2, eq=2, rel1=1, rel2=2, rel3=3, imp=2, all=1)
arity["not"] = 1
formula_children = {"all", "imp", "not"}
signatures = {
    "source": {"rel1":0, "rel2":2, "rel3":1},
    "DoubleS": {"fn0":0, "fn1":1, "fn2":1, "rel2":0},
    "NAT0": {"fn1":0, "rel2":0},
}

def inspect(mode):
    widths, values, sizes = [], [], []
    kinds = bytearray()
    root = None
    with Path(mode + ".dag").open() as stream:
        for line in stream:
            tag, *args = line.split()
            if tag == "root":
                assert args == [mode, str(len(sizes)-1)] and stream.read() == ""
                root = len(sizes)-1
                break
            assert tag in arity
            nums = [int(args.pop(0))] if tag in census.NUMERIC else []
            children = list(map(int,args))
            if nums:
                assert nums[0] >= 0
                assert tag == "var" or nums[0] <= signatures[mode].get(tag,-1)
            assert len(children) == arity[tag] and all(0 <= i < len(sizes) for i in children)
            assert all(kinds[i] == (tag in formula_children) for i in children)
            kinds.append(tag not in census.TERMS)
            width = nums[0]+1 if tag == "var" else max((widths[i] for i in children), default=0)
            widths.append(max(0, width-int(tag=="all")))
            sizes.append(census.node(tag, nums, [sizes[i] for i in children]))
            record = " ".join([tag, *map(str,nums), *(values[i].hex() for i in children)]) + "\n"
            values.append(hashlib.sha256(record.encode("ascii")).digest())
    assert root is not None and kinds[root] and widths[root]==0
    got = census.output(sizes[root])
    expected = counts["encoded_C" if mode=="source" else mode]
    for key, n in got.items():
        assert n == expected[key], (mode, key, n, expected[key])
    return dict(root=root, rows=len(sizes), term_rows=kinds.count(0), formula_rows=kinds.count(1),
                required_outer_slots=widths[root], structural_sha256=values[root].hex(), census=got)

print(json.dumps({m:inspect(m) for m in ("source","NAT0","DoubleS")}, indent=2))
