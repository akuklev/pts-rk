"""Freeze the registered source DAG and recursively check both kernels.

Run from the checkout with the pinned switch active. The first argument is
the successful registered Dune default directory, the second the completed
source-only erasure-substitution replay, and the third a fresh work directory.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
import sys
import tarfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


repo = Path.cwd()
build, prior, work = (Path(p).resolve() for p in sys.argv[1:])
dest = Path(__file__).resolve().parent
work.mkdir()
sources = work / "sources"
sources.mkdir()
evidence = work / "evidence"
evidence.mkdir()
old = json.loads((prior / "inventory.json").read_text())
assert json.loads((prior / "evidence/result.json").read_text())["context_matches"]
for name, expected in old["sources"].items():
    if name.startswith("upstream/") or name in ("checker.py", "linux.py", "candidate/dune-project"):
        assert digest(prior / name) == expected
        target = sources / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(prior / name, target)
runner = sources / "linux.py"
code = runner.read_text()
assert code.count('"-j","6"') == 1
runner.write_text(code.replace('"-j","6"', '"-j",os.environ.get("ROCQ_JOBS","1")'))

scope = Path("theories/self_consistency/manuscript_step2/source_coherence/assignments")
headers, edges, libs, project, origins = {}, {}, {}, {}, {}


def library(folder):
    if folder in headers:
        return headers[folder]
    relative = folder.relative_to(build)
    registration = repo / relative / "dune"
    name = re.search(r"\(rocq\.theory\s+\(name\s+([^\s)]+)", registration.read_text())[1]
    headers[folder] = name
    registration_copy = sources / "registered" / relative / "dune"
    registration_copy.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(registration, registration_copy)
    depfile, = folder.glob(".*.theory.d")
    for line in depfile.read_text().splitlines():
        left, right = line.split(":", 1)
        obj = folder / left.split()[0]
        if obj.suffix == ".vo":
            children = [Path(os.path.normpath(folder / s)) for s in right.split() if s.endswith(".vo")]
            edges[obj] = [p for p in children if p.is_relative_to(build)]
    return name


roots = [build / scope / name for name in (
    "weakening/Graft.vo", "weakening/Constructor.vo", "weakening/SelectedProduct.vo",
    "chosen/Top.vo", "chosen/Thinning.vo", "chosen/Quoted.vo",
)]
assert roots
reports = []
for p in roots:
    for name in re.findall(r"^Print Assumptions ([\w']+)\.", p.with_suffix(".v").read_text(), re.M):
        reports.append(library(p.parent) + "." + p.stem + "." + name)
todo = roots.copy()
while todo:
    obj = todo.pop()
    if obj in project:
        continue
    ns = library(obj.parent)
    name = ns + "." + obj.stem
    original = obj.with_suffix(".v").relative_to(build)
    assert digest(build / original) == digest(repo / original), original
    path = Path("candidate") / ns / original.name
    target = sources / path
    target.parent.mkdir(exist_ok=True)
    assert not target.exists()
    shutil.copyfile(build / original, target)
    binary = work / "objects" / ns / obj.name
    binary.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(obj, binary)
    project[obj] = name
    origins[str(path)] = str(original)
    deps = edges[obj]
    libs.setdefault(ns, set()).update(library(p.parent) for p in deps if p.parent != obj.parent)
    todo.extend(deps)

for ns, deps in libs.items():
    (sources / "candidate" / ns / "dune").write_text(
        "(rocq.theory (name " + ns + ") (theories Stdlib Equations Ltac2 " + " ".join(sorted(deps)) + "))\n")
names = [project[p] for p in roots]
lines = ["Require " + name + "." for name in names]
for name in reports:
    lines += [f"Check {name}.", f'Goal True. idtac "BEGIN {name}". Abort.', f"Print Assumptions {name}.",
              f'Goal True. idtac "END {name}". Abort.']
(sources / "reports.v").write_text("\n".join(lines) + "\n")
write(sources / "original-paths.json", origins)
meta = dict(roots=names, reports=reports, pristine=old["pristine"], libraries=sorted(libs),
            project_modules=sorted(project.values()),
            sources={str(p.relative_to(sources)): digest(p) for p in sources.rglob("*") if p.is_file()})
write(sources / "inventory.json", meta)
helper = runpy.run_path(str(sources / "checker.py"))
run = helper["Checks"](evidence, os.environ).run
versions = run("versions", ["opam", "list", "--installed", "--short", "--columns=name,version", *helper["PINNED"]], repo)
assert dict(line.split() for line in versions.read_text().splitlines() if line.split() and line.split()[0] in helper["PINNED"]) == helper["PINNED"]
flags = [s for ns in sorted(libs, key=lambda lib: (lib.count("."), lib))
         for s in ("-Q", work / "objects" / ns, ns)]
out = run("reports", ["rocq", "repl", "-q", "-batch", *flags, "-l", sources / "reports.v"], work).read_text()
for name in reports:
    assert re.search("BEGIN " + re.escape(name) + r"\s+Closed under the global context\s+END " + re.escape(name), out), name

footers, counts = {}, {}
for label, directory, maps, requested in [
    ("pristine", prior / "upstream-build/default", ["-Q", prior / "upstream-build/default/PTSrk", "PTSrk"], ["PTSrk.Ranks"]),
    ("candidate", work / "objects", flags, names),
]:
    log = run(label + "-kernel", ["rocq", "check", "-o", "-bytecode-compiler", "yes", *maps, *requested], work).read_bytes()
    assert b"Modules were successfully checked" in log
    footers[label] = log[log.index(b"CONTEXT SUMMARY"):]
    checked = {s.decode() for s in re.findall(rb"^Checking library: (\S+)\s*$", log, re.M)}
    hashes = {}
    for entry in set(re.findall(rb"^\[intern (.+?\.vo) \.\.\.", log, re.M)):
        path = Path(os.fsdecode(entry)).resolve()
        if path.is_relative_to(directory):
            name = path.parent.name + "." + path.stem
        else:
            name = next((".".join(path.with_suffix("").parts[path.parts.index(part):])
                         for part in ("Corelib", "Stdlib") if part in path.parts), None)
            if name is None and "/lib/coq/theories/" in str(path):
                name = "Corelib." + ".".join(Path(str(path).split("/lib/coq/theories/", 1)[1]).with_suffix("").parts)
            if name is None:
                marker = "/lib/coq/user-contrib/"
                assert marker in str(path), path
                name = ".".join(Path(str(path).split(marker, 1)[1]).with_suffix("").parts)
        assert name not in hashes, name
        hashes[name] = digest(path)
    assert set(hashes) == checked
    assert set(requested) <= checked
    if label == "candidate":
        assert set(meta["project_modules"]) <= checked
    write(evidence / (label + "-objects.json"), hashes)
    counts[label] = len(checked)
assert footers["candidate"] == footers["pristine"] == (prior / "evidence/context.txt").read_bytes()
(evidence / "context.txt").write_bytes(footers["candidate"])
stage_dir = Path(os.environ["ASSIGN_REGISTERED_RUN"])
assert (stage_dir / "exit.txt").read_text().strip() == "0"
assert " -j 1 " in (stage_dir / "command.txt").read_text()
shutil.copytree(stage_dir, evidence / "registered-build")
for path, archive_name in [(sources, "sources.tar.gz"), (evidence, "evidence.tar.gz")]:
    with tarfile.open(dest / archive_name, "w:gz", compresslevel=5) as archive:
        for p in sorted(path.rglob("*")):
            if p.is_file():
                archive.add(p, str(p.relative_to(path)))
write(dest / "receipt.json", dict(roots=names, closed=reports, project_modules=len(project), recursive=counts,
     pristine=meta["pristine"], context_matches=True, context_sha256=digest(evidence / "context.txt"),
     registered_directory=str(build), platform=platform.platform(), versions=helper["PINNED"],
     sources_sha256=digest(dest / "sources.tar.gz"), evidence_sha256=digest(dest / "evidence.tar.gz"),
     inventory_sha256=digest(sources / "inventory.json"), verified_with_sha256=digest(Path(__file__))))
print(counts, len(project), len(reports), flush=True)
