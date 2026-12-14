"""Freeze the transitive project source inputs and match shared kernel sources to pristine Git."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

audit = Path(__file__).resolve().parent
repo = next(p for p in audit.parents if (p / ".git").is_dir())
theories = repo / "theories"
dest = Path(sys.argv[1]).resolve()
dest.mkdir(parents=True, exist_ok=False)
src = dest / "src"
lib = {}
for d in theories.rglob("dune"):
    match = re.search(r"\(rocq\.theory\s+\(name ([\w.]+)\)", d.read_text())
    if match:
        lib[match[1]] = d.parent
lib["PropagationAudit"] = Path(sys.argv[2]).resolve() if len(sys.argv)>2 else audit
pristine = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
roots = ["PropagationAudit.Probe", "PTSrk.Ranks"]
graph = {}
hashes = {}
def visit(key):
    if key in graph:
        return
    library, unit = key.rsplit(".", 1)
    path = lib[library] / (unit + ".v")
    data = path.read_bytes()
    deps = set()
    contents = data.decode()
    for namespace, names in re.findall(r"^From ([\w.]+) Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.", contents, re.M):
        if namespace in lib:
            deps.update(namespace + "." + m for m in names.replace("-(notations)", "").split())
        elif namespace.split(".")[0] not in {"Stdlib","Coq","Corelib","Equations"}:
            raise ValueError((key,namespace))
    for names in re.findall(r"^Require\s+(?:(?:Import|Export)\s+)?([\w\s.]+?)\.(?=\s|$)", contents, re.M):
        for name in names.split():
            n, _, m = name.rpartition(".")
            n = n or library
            if n in lib and (lib[n]/(m+".v")).is_file():
                deps.add(n+"."+m)
    graph[key] = sorted(deps)
    if library == "PTSrk":
        assert data == subprocess.check_output(["git","show",pristine+":theories/"+path.name], cwd=repo)
    if key == roots[0]:
        data = re.sub(r"^Print Assumptions ([\w.]+)\.", lambda m:
            f'Goal True. idtac "BEGIN {m[1]}". Abort.\n{m[0]}\nGoal True. idtac "END {m[1]}". Abort.', contents, flags=re.M).encode()
    out = src/library/path.name
    out.parent.mkdir(exist_ok=True, parents=True)
    out.write_bytes(data)
    hashes[str(out.relative_to(src))] = hashlib.sha256(data).hexdigest()
    for dep in sorted(deps):
        visit(dep)
for root in roots:
    visit(root)
manifest = dict(roots=roots, project_revision=subprocess.check_output(["git","rev-parse","HEAD"],cwd=repo,text=True).strip(),
                pristine=pristine, sources=hashes, dependencies=graph)
(dest/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
shutil.copyfile(audit/"worker.py",dest/"worker.py")
shutil.copyfile(audit/"registered.py",dest/"registered.py")
print(len(graph), "project inputs")

