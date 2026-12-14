"""Check every observed arena row against the pinned native constructor table."""
import gzip
import json
from pathlib import Path
import sys
from convert import FORMULAS, ROOT, anchor_from_readback, require

source, readback = map(Path, sys.argv[1:])
variables = {}
seen = 0
with gzip.open(source, "rt", encoding="ascii") as native, readback.open() as arena:
    for i, line in enumerate(native):
        op, *fields = line.split()
        if op == "root":
            require(line == f"root NAT0 {ROOT}\n" and not native.read(1), "native footer")
            break
        args = list(map(int, fields))
        if op == "var":
            variables[i] = args[0]
            continue
        if op in ("eq", "rel2"):
            args = args[:-2] + [variables[t] for t in args[-2:]]
        else:
            args = [j+1 for j in args]
        expected = f"{i+1} {op} " + " ".join(map(str, args)) + "\n"
        require(arena.readline() == expected, f"arena row {i+1} differs")
        seen += 1
    require(seen == FORMULAS and not arena.read(1), "arena coverage")

root_hash = anchor_from_readback(readback)
print(json.dumps(dict(matching_formula_rows=seen, term_rows=len(variables), structural_sha256=root_hash)))
