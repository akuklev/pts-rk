"""Translate the pinned CTS1 sentence into concrete structural term/formula IDs."""
from functools import cache
import gzip
import hashlib
import json
from pathlib import Path
import sys
import tarfile

here = Path(__file__).resolve().parent
size = here.parent.parent / "size"
work = Path(sys.argv[1])
sys.setrecursionlimit(8000)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Table:
    def __init__(self):
        self.rows = []
        self.ids = {}

    def put(self, *row):
        i = self.ids.get(row)
        if i is None:
            i = len(self.rows)
            if i >= 1_000_000:
                raise ValueError("structural row budget")
            self.ids[row] = i
            self.rows.append(row)
        return i


def numbers(text):
    return tuple(map(int, text.split(","))) if text else ()


def source_table():
    data = gzip.decompress((here.parent / "encoded-C.cts.gz").read_bytes())
    assert sha(data) == "82552f1e2d770493f6e0d12bb9410f3eb9f3f23d930ca94aa9ffbe7f4669aa50"
    header, *lines = data.decode().splitlines()
    magic, root, count = header.split("|")
    assert magic == "cts1" and int(count) == len(lines)
    nodes = [line.split("|") for line in lines]
    table = Table()

    @cache
    def visit(i, env):
        ident, arity, op, *fields = nodes[i]
        assert int(ident) == i and len(env) == int(arity)
        if op == "atom":
            tag = int(fields[0])
            vs = [table.put("var", env[k]) for k in numbers(fields[1])]
            return table.put(*(("eq",), ("rel1",0), ("rel2",0), ("rel2",1),
                               ("rel2",2), ("rel3",0), ("rel3",1))[tag], *vs)
        if op == "not":
            return table.put(op, visit(int(fields[0]), env))
        if op == "all":
            under = (0,) * int(fields[1]) + tuple(k+1 for k in env)
            return table.put(op, visit(int(fields[0]), under))
        assert op == "imp"
        left, lm, right, rm = fields
        return table.put(op, visit(int(left), tuple(env[k] for k in numbers(lm))),
                         visit(int(right), tuple(env[k] for k in numbers(rm))))

    root = visit(int(root), ())
    visit.cache_clear()
    return table, root


with tarfile.open(size / "controls.tar.gz") as archive:
    raw = archive.extractfile("templates.dag").read()
assert sha(raw) == "1093c0a1baa0b8482a18388a71addb9bb726df3f6726ee8fddeac59f5704adbe"
templates, roots = [], {}
for line in raw.decode().splitlines():
    op, *fields = line.split()
    if op == "root":
        mode, name, i = fields
        roots[mode, name] = int(i)
    else:
        templates.append((op, *map(int,fields)))


def translate(source, root, mode):
    target = Table()
    numeric = {"var", "fn0", "fn1", "fn2", "rel1", "rel2", "rel3"}

    @cache
    def apply_template(name, args):
        @cache
        def read(i, depth):
            op, *fields = templates[i]
            if op == "var":
                x, = fields
                return target.put("var", x if x < depth else depth + args[x-depth])
            k = int(op in numeric)
            return target.put(op, *fields[:k],
                              *(read(child, depth + int(op == "all")) for child in fields[k:]))
        result = read(roots[mode,name], 0)
        read.cache_clear()
        return result

    translated = []
    domain = apply_template("domain", (0,))
    for op, *args in source.rows:
        if op == "var":
            value = target.put(op, args[0])
        elif op.startswith("rel"):
            r, *ts = args
            name = {"rel1":["zero"], "rel2":["order","succ","exp"], "rel3":["add","mul"]}[op][r]
            slots = tuple(source.rows[t][1] for t in ts)
            value = apply_template(name, slots)
        elif op == "all":
            value = target.put("all", target.put("imp", domain, translated[args[0]]))
        else:
            value = target.put(op, *(translated[i] for i in args))
        translated.append(value)
    return target, translated[root]


def save(table, root, mode):
    # Implicit row IDs are consecutive from zero. Discard scratch-only nodes.
    numeric = {"var", "fn0", "fn1", "fn2", "rel1", "rel2", "rel3"}
    used, pending = set(), [root]
    while pending:
        i = pending.pop()
        if i not in used:
            used.add(i)
            pending.extend(table.rows[i][1+int(table.rows[i][0] in numeric):])
    remap = {}
    path = work / (mode + ".dag")
    with path.open("w", newline="\n") as out:
        for i in sorted(used):
            op, *fields = table.rows[i]
            k = int(op in numeric)
            print(op,*fields[:k],*(remap[j] for j in fields[k:]),file=out)
            remap[i] = len(remap)
        print("root", mode, remap[root], file=out)
    raw = path.read_bytes()
    (work / (mode+".dag.gz")).write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))
    return dict(sha256=sha(raw), rows=len(remap), root=remap[root], bytes=len(raw))


if __name__ == "__main__":
    src, root = source_table()
    report = {"source":save(src,root,"source")}
    for mode in ("DoubleS", "NAT0"):
        target, end = translate(src,root,mode)
        report[mode] = save(target,end,mode)
    print(json.dumps(report,indent=2))
