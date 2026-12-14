"""Check a source-only Linux snapshot prepared from the Dune dependency inventory."""
from pathlib import Path
import json
import os
import re
import runpy

base = Path(__file__).resolve().parent
shared = runpy.run_path(str(base/"checker.py"))
work = base/"evidence"
work.mkdir()
runner = shared["Checks"](work, os.environ)
run = runner.run
info = json.loads((base/"inventory.json").read_text())
for name,sha in info["sources"].items():
    assert shared["digest"](base/name) == sha, name
versions = run("versions",["opam","list","--installed","--short","--columns=name,version",*shared["PINNED"]],base)
assert dict(l.split() for l in versions.read_text().splitlines() if l.split() and l.split()[0] in shared["PINNED"]) == shared["PINNED"]
counts, footers = {}, []
for phase, roots in [("upstream",["PTSrk.Ranks"]),("candidate",info["roots"])]:
    source = base/phase
    build = base/(phase+"-build")
    targets = [p.rsplit(".",1) for p in roots]
    run(phase+"-build",["dune","build","--root",source,"--build-dir",build,"--cache=disabled",
        "--no-buffer","--display=short","-j",os.environ.get("DIRECT_R_JOBS","6"),*[lib+"/"+unit+".vo" for lib,unit in targets]], source)
    maps = [a for lib in info["libraries"] if (source/lib).is_dir() for a in ("-Q",build/"default"/lib,lib)]
    if phase == "candidate":
        txt = run("reports",["rocq","repl","-q","-batch",*maps,"-l",base/"reports.v"],base).read_text()
        for report in info["reports"]:
            assert re.search("BEGIN "+re.escape(report)+r"\s+Closed under the global context\s+END "+re.escape(report),txt)
    kernel = run(phase+"-kernel",["rocq","check","-o","-bytecode-compiler","yes",*maps,*roots],source).read_bytes()
    checked = {s.decode() for s in re.findall(rb"^Checking library: (\S+)\s*$",kernel,re.M)}
    assert set(roots) <= checked and b"Modules were successfully checked" in kernel
    if phase == "candidate":
        assert set(info["project_modules"]) <= checked
    footers.append(kernel[kernel.index(b"CONTEXT SUMMARY"):])
    counts[phase] = len(checked)
assert footers[0] == footers[1]
(work/"context.txt").write_bytes(footers[0])
shared["write_json"](work/"result.json",dict(checked=counts,reports=info["reports"],pristine=info["pristine"],
    source_inventory=shared["digest"](base/"inventory.json"),version=shared["PINNED"],context_matches=True))
