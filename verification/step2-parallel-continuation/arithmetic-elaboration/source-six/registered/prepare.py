"""Package just the project sources reached by the registered Dune targets."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys

repo = Path.cwd()
build = Path(sys.argv[1]).resolve()/"default"
out = Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=False)
step = Path("theories/self_consistency/manuscript_step2")
core = step/"arithmetic_elaboration/source_six"
roots = ["SignedRows","BinderSigned","ChurchCongruence"]
names = ["SignedRows.diagonal","SignedRows.beta","SignedApplication.binary_application",
         "BinderSigned.lambda_body","Receiver.application_answers","ChurchCongruence.product_fields"]
baseline = repo/"_build/nov30-measured-terminal-linux-sources"
prior = json.loads((baseline/"inventory.json").read_text())
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
for file in (baseline/"upstream").rglob("*"):
    if file.is_file():
        assert sha(file)==prior["sources"][str(file.relative_to(baseline))]
shutil.copytree(baseline/"upstream",out/"upstream")
for path in ("linux.py","checker.py"):
    shutil.copyfile(baseline/path,out/path)
libs = {}
edges = {}
def library(folder):
    if folder in libs:
        return libs[folder]
    path, = folder.glob(".*.theory.d")
    dune = (repo/folder.relative_to(build)/"dune").read_text()
    lib = re.search(r"\(rocq\.theory\s+\(name\s+([^\s)]+)", dune)[1]
    libs[folder] = lib
    for line in path.read_text().splitlines():
        left, right = line.split(":",1)
        obj = left.split()[0]
        if obj.endswith(".vo"):
            deps = [Path(os.path.normpath(folder/p)) for p in right.split() if p.endswith(".vo")]
            edges[folder/obj] = [p for p in deps if p.is_relative_to(build)]
    return lib
pending = [(build/core/(n+".vo")).resolve() for n in roots]
seen = set()
dependencies = {}
while pending:
    obj = pending.pop()
    if obj in seen:
        continue
    seen.add(obj)
    lib = library(obj.parent)
    deps = edges[obj]
    dependencies.setdefault(lib,set()).update(library(p.parent) for p in deps if p.parent!=obj.parent)
    dest = out/"candidate"/lib
    dest.mkdir(exist_ok=True,parents=True)
    src = obj.with_suffix(".v")
    assert sha(src)==sha(repo/src.relative_to(build))
    shutil.copyfile(src,dest/src.name)
    pending.extend(deps)
(out/"candidate/dune-project").write_text((baseline/"candidate/dune-project").read_text())
for lib,deps in dependencies.items():
    (out/"candidate"/lib/"dune").write_text("(rocq.theory (name "+lib+") (theories Stdlib Equations Ltac2 "+" ".join(sorted(deps))+"))\n")
reports = ["ManuscriptSourceSix."+n for n in names]
text = "".join("Require ManuscriptSourceSix."+n+".\n" for n in sorted({r.split(".")[0] for r in names}))
for report in reports:
    text+=f'Goal True. idtac "BEGIN {report}". Abort.\nPrint Assumptions {report}.\nGoal True. idtac "END {report}". Abort.\n'
(out/"reports.v").write_text(text)
projects = sorted(libs[o.parent]+"."+o.stem for o in seen)
meta=dict(libraries=sorted(dependencies,key=lambda n:(n.count("."),n)),roots=["ManuscriptSourceSix."+n for n in roots],
          project_modules=projects,reports=reports,pristine=prior["pristine"],
          sources={str(p.relative_to(out)):sha(p) for p in sorted(out.rglob("*")) if p.is_file()})
(out/"inventory.json").write_text(json.dumps(meta,indent=2)+"\n")
print(out, len(projects), flush=True)
