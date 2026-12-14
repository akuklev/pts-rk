"""Package the exact source closure reached by the registered substitution roots."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys

repo = Path.cwd()
build, pristine, dest = map(lambda name: Path(name).resolve(), sys.argv[1:])
dest.mkdir()
step = Path("theories/self_consistency/manuscript_step2/erasure_operations/substitute")
endpoints = {
    ("core", "Induction"): ["walk"],
    ("fixed", "Provider"): ["start", "provider"],
    ("fixed", "Prices"): ["geometry", "source_slot"],
    ("fixed", "Allocate"): ["with_tables"],
    ("fixed", "Endpoint"): ["in_tables", "construct"],
    ("source", "OriginalProvider"): ["provider"],
    ("handoff", "Agreement"): ["agrees", "beta", "at_digit", "from_frame"],
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


initial = json.loads((pristine / "inventory.json").read_text())
for file in (pristine / "upstream").rglob("*"):
    if file.is_file():
        assert digest(file) == initial["sources"][str(file.relative_to(pristine))]
shutil.copytree(pristine / "upstream", dest / "upstream")
for name in ("linux.py", "checker.py", "candidate/dune-project"):
    assert digest(pristine / name) == initial["sources"][name]
    (dest / name).parent.mkdir(exist_ok=True)
    shutil.copyfile(pristine / name, dest / name)

names = {}
edges = {}
libraries = {}


def namespace(folder):
    if folder in names:
        return names[folder]
    stanza = repo / folder.relative_to(build) / "dune"
    name = re.search(r"\(rocq\.theory\s+\(name\s+([^\s)]+)", stanza.read_text())[1]
    names[folder] = name
    depfile, = folder.glob(".*.theory.d")
    for line in depfile.read_text().splitlines():
        left, right = line.split(":", 1)
        unit = left.split()[0]
        if unit.endswith(".vo"):
            deps = [Path(os.path.normpath(folder / p)) for p in right.split() if p.endswith(".vo")]
            edges[folder / unit] = [dep for dep in deps if dep.is_relative_to(build)]
    return name


roots = []
reports = []
for (folder, unit), theorems in endpoints.items():
    obj = build / step / folder / (unit + ".vo")
    qualified = namespace(obj.parent) + "." + unit
    roots.append((obj, qualified))
    reports.extend(qualified + "." + theorem for theorem in theorems)
seen = set()
pending = [obj for obj, _ in roots]
index = {}
while pending:
    obj = pending.pop()
    if obj in seen:
        continue
    seen.add(obj)
    ns = namespace(obj.parent)
    dependencies = edges[obj]
    libraries.setdefault(ns, set()).update(namespace(p.parent) for p in dependencies if p.parent != obj.parent)
    source = obj.with_suffix(".v")
    path = source.relative_to(build)
    assert digest(source) == digest(repo / path), path
    out = dest / "candidate" / ns / source.name
    out.parent.mkdir(exist_ok=True)
    assert not out.exists(), out
    shutil.copyfile(source, out)
    index[str(out.relative_to(dest))] = str(path)
    pending.extend(dependencies)

for ns, deps in libraries.items():
    (dest / "candidate" / ns / "dune").write_text(
        "(rocq.theory (name " + ns + ") (theories Stdlib Equations Ltac2 " + " ".join(sorted(deps)) + "))\n"
    )
probe = "".join("Require " + root + ".\n" for _, root in roots)
for r in reports:
    probe += f'Check {r}.\nGoal True. idtac "BEGIN {r}". Abort.\nPrint Assumptions {r}.\nGoal True. idtac "END {r}". Abort.\n'
(dest / "reports.v").write_text(probe)
(dest / "original-paths.json").write_text(json.dumps(index, sort_keys=True, indent=2) + "\n")
meta = dict(roots=[root for _, root in roots], reports=reports, pristine=initial["pristine"],
            libraries=sorted(libraries, key=lambda n: (n.count("."), n)),
            project_modules=sorted(names[p.parent] + "." + p.stem for p in seen),
            sources={str(p.relative_to(dest)): digest(p) for p in sorted(dest.rglob("*")) if p.is_file()})
(dest / "inventory.json").write_text(json.dumps(meta, sort_keys=True, indent=2) + "\n")
print(f"{len(seen)} project modules, {len(reports)} declaration reports, {len(libraries)} namespaces")
