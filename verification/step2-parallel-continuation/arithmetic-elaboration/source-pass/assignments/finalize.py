"""Verify the independent tag-table generalization against the recursive run.

Run after verify.py with the frozen work directory, the final normal Dune
default directory and a new evidence directory. The one changed object is
checked directly. Every other candidate object must match the recursive
check byte for byte, including the installed libraries.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import sys
import tarfile

base, build, work = (Path(p).resolve() for p in sys.argv[1:])
work.mkdir()
dest = Path(__file__).resolve().parent
sources = base / "sources"
old = base / "evidence"
source = "candidate/ManuscriptSourceAssignments/ConversionAction.v"
unit = "ManuscriptSourceAssignments.ConversionAction"
helper = runpy.run_path(str(sources / "checker.py"))
digest, write = helper["digest"], helper["write_json"]
run = helper["Checks"](work, os.environ).run
receipt = json.loads((dest / "receipt.json").read_bytes())
assert "amendment" not in receipt
assert digest(dest / "sources.tar.gz") == receipt["sources_sha256"]
assert digest(dest / "evidence.tar.gz") == receipt["evidence_sha256"]
meta = json.loads((sources / "inventory.json").read_bytes())
assert digest(sources / "inventory.json") == receipt["inventory_sha256"]
original = json.loads((sources / "original-paths.json").read_bytes())
final = json.loads((old / "candidate-objects.json").read_bytes())
source_changes, object_changes = [], []
for name, path in original.items():
    current = build / path
    assert digest(current) == digest(Path(path)), path
    qualified = Path(name).parent.name + "." + Path(name).stem
    if digest(current) != meta["sources"][name]:
        source_changes.append(name)
    if digest(current.with_suffix(".vo")) != final[qualified]:
        object_changes.append(qualified)
assert source_changes == [source] and object_changes == [unit], (source_changes, object_changes)


def logical(path):
    if path.is_relative_to(base / "objects") or path.is_relative_to(work / "objects"):
        return path.parent.name + "." + path.stem
    for segment in ("Corelib", "Stdlib"):
        if segment in path.parts:
            return ".".join(path.with_suffix("").parts[path.parts.index(segment):])
    for segment, prefix in (("/lib/coq/theories/", "Corelib."), ("/lib/coq/user-contrib/", "")):
        if segment in str(path):
            return prefix + ".".join(Path(str(path).split(segment, 1)[1]).with_suffix("").parts)
    raise ValueError(path)


def objects(log):
    paths = {Path(os.fsdecode(p)).resolve() for p in re.findall(rb"^\[intern (.+?\.vo) \.\.\.", log, re.M)}
    return {logical(p): digest(p) for p in paths}


assert objects((old / "candidate-kernel.log").read_bytes()) == final
ns = unit.rsplit(".", 1)[0]
override = work / "objects" / ns
shutil.copytree(base / "objects" / ns, override)
new = build / original[source]
shutil.copyfile(new.with_suffix(".vo"), override / new.with_suffix(".vo").name)
final[unit] = digest(override / new.with_suffix(".vo").name)
flags = [v for name in sorted(meta["libraries"], key=lambda n: (n.count("."), n))
         for v in ("-Q", override if name == ns else base / "objects" / name, name)]
checks = run("reports", ["rocq", "repl", "-q", "-batch", *flags, "-l", sources / "reports.v"], work).read_text()
for name in meta["reports"]:
    assert re.search("BEGIN " + re.escape(name) + r"\s+Closed under the global context\s+END " + re.escape(name), checks)
log = run("amended-kernel", ["rocq", "check", "-o", "-bytecode-compiler", "yes", *flags, "Stdlib.Arith.PeanoNat",
                              "Corelib.ssr.ssrunder", "-norec", unit], work).read_bytes()
assert unit.encode() in re.findall(rb"^Checking library: (\S+)\s*$", log, re.M)
assert b"Modules were successfully checked" in log
assert log[log.index(b"CONTEXT SUMMARY"):] == (old / "context.txt").read_bytes()
assert all(final[name] == value for name, value in objects(log).items())
write(work / "current-objects.json", final)

normal = Path(os.environ["ASSIGN_REGISTERED_RUN"])
assert (normal / "exit.txt").read_text().strip() == "0"
assert " -j 1 " in (normal / "command.txt").read_text()
shutil.copytree(normal, work / "registered-build")
for name in ("ConversionAction.v", "inventory.json"):
    shutil.copyfile(sources / (source if name.endswith(".v") else name), work / ("recursive-" + name))
write(work / "recursive-receipt.json", receipt)
meta["sources"][source] = digest(new)
write(work / "inventory.json", meta)
packed = work / "sources.tar.gz"
with tarfile.open(packed, "w:gz", compresslevel=5) as archive:
    for original_file in sorted(sources.rglob("*")):
        if original_file.is_file():
            key = str(original_file.relative_to(sources))
            replacement = {source: new, "inventory.json": work / "inventory.json"}.get(key, original_file)
            archive.add(replacement, key)
with tarfile.open(dest / "amendment.tar.gz", "w:gz", compresslevel=5) as archive:
    for file in sorted(work.rglob("*")):
        if file.is_file() and not file.is_relative_to(work / "objects") and file != packed:
            archive.add(file, str(file.relative_to(work)))
receipt.update(sources_sha256=digest(packed), inventory_sha256=digest(work / "inventory.json"),
               amendment=dict(unit=unit, object_sha256=final[unit], source_sha256=digest(new),
                              directly_checked_total=len(final), identical_to_recursive=len(final)-1,
                              baseline_inventory_sha256=digest(sources / "inventory.json"),
                              evidence_sha256=digest(dest / "amendment.tar.gz"),
                              verifier_sha256=digest(Path(__file__))))
shutil.copyfile(packed, dest / "sources.tar.gz")
write(dest / "receipt.json", receipt)
print(len(final), "directly covered,", len(meta["reports"]), "closed", flush=True)
