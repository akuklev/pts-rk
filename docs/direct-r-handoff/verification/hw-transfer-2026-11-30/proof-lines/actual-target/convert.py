"""Stream the pinned NAT0 DAG into the existing proof-lines target1 format."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

ZIP_SHA = "84cf1422d0c5c7fbc7c6797abeb5f8170d3185a1156485dabc4387e4bd010d7e"
RAW_SHA = "de54bdb6f84d27271444f3c966237f9505716b70e09e5ff1d0275ea22b68af33"
ANCHOR = "adc6c4a531c142d67b0487b7dcba645ab14b0a86a39c044cf36c6d4d915e61df"
ROOT = 305755
ROWS = ROOT + 1
FORMULAS = 305606
RAW_BYTES = 3805656


def require(ok, message):
    if not ok:
        raise ValueError(message)


def natural(word):
    require(word.isascii() and word.isdecimal() and len(word) <= 7, "invalid natural")
    return int(word)


def sha_record(tag, fields):
    return hashlib.sha256((" ".join([tag, *fields]) + "\n").encode("ascii")).hexdigest()


def convert(source, output):
    require(source.stat().st_size == 974570, "gzip size")
    require(hashlib.sha256(source.read_bytes()).hexdigest() == ZIP_SHA, "gzip digest")
    kinds = bytearray()  # 0 for variables, 1 for formulas
    variables = {}
    source_hash = hashlib.sha256()
    byte_count = 0
    formula_count = 0
    temporary = output.with_suffix(output.suffix + ".partial")
    with gzip.open(source, "rb") as inp, temporary.open("xb") as out:
        out.write(f"(target1 H {ROOT+1} (\n".encode("ascii"))
        for i in range(ROWS):
            line = inp.readline(128)
            require(line.endswith(b"\n"), "missing or overlong row")
            source_hash.update(line)
            byte_count += len(line)
            tag, *fields = line.decode("ascii").split()
            args = [natural(k) for k in fields]
            if tag == "var" and len(args) == 1:
                require(args[0] <= 149, "variable exceeds pinned target range")
                variables[i] = args[0]
                kinds.append(0)
                continue

            def child(j, formula):
                require(j < i and kinds[j] == formula, f"row {i}: invalid child {j}")
                return j + 1 if formula else f"(var {variables[j]})"

            if tag in ("all", "not", "imp") and len(args) == (2 if tag == "imp" else 1):
                node = f"({tag} {' '.join(str(child(j, True)) for j in args)})"
            elif tag == "eq" and len(args) == 2:
                node = f"(leaf (eq {child(args[0], False)} {child(args[1], False)}))"
            elif tag == "rel2" and len(args) == 3:
                node = f"(leaf (rel2 {args[0]} {child(args[1], False)} {child(args[2], False)}))"
            else:
                raise ValueError(f"unexpected NAT0 row {i}: {line!r}")
            out.write(f"({i+1} {node})\n".encode("ascii"))
            kinds.append(1)
            formula_count += 1
        footer = inp.readline(128)
        require(footer == f"root NAT0 {ROOT}\n".encode() and inp.read(1) == b"", "root/footer")
        source_hash.update(footer)
        byte_count += len(footer)
        require(kinds[ROOT] and formula_count == FORMULAS and len(variables) == 150, "row sorts")
        require(source_hash.hexdigest() == RAW_SHA and byte_count == RAW_BYTES, "decompressed digest/size")
        out.write(b"))\n")
    temporary.rename(output)
    return dict(root_id=ROOT+1, source_rows=ROWS, formula_rows=formula_count,
                term_rows=len(variables), raw_bytes=byte_count, raw_sha256=source_hash.hexdigest())


def anchor_from_readback(path):
    """Input here comes from entries looked up in the built Rocq arena."""
    formulas = {}
    variables = {}
    with path.open() as stream:
        for line in stream:
            ident, tag, *fields = line.split()
            i = natural(ident)
            require(i > 0 and i not in formulas, "repeated readback ID")
            nums = [natural(n) for n in fields]
            if tag in ("eq", "rel2"):
                require(len(nums) == (2 if tag == "eq" else 3), "atomic arity")
                args = []
                if tag == "rel2":
                    args.append(str(nums.pop(0)))
                for v in nums:
                    if v not in variables:
                        variables[v] = sha_record("var", [str(v)])
                    args.append(variables[v])
            else:
                require(tag in ("imp", "all", "not") and len(nums) == (2 if tag == "imp" else 1), "connective")
                args = [formulas[j] for j in nums]
            formulas[i] = sha_record(tag, args)
    require(len(formulas) == FORMULAS and len(variables) == 150, "incomplete arena readback")
    result = formulas[ROOT+1]
    require(result == ANCHOR, "converted root structural anchor")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(convert(args.source, args.output)))
