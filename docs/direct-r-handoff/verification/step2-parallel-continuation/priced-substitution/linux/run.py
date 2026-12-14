"""Run one sequential fresh Dune/kernel comparison on the frozen source archive."""
import json
import os
from pathlib import Path
import platform
import sys
import re
import runpy

root = Path(__file__).resolve().parent
common = runpy.run_path(str(root/"checker.py"))
ev = root/"evidence"
mode = sys.argv[1] if len(sys.argv) > 1 else "all"
assert mode in ("all","upstream","candidate")
ev.mkdir(exist_ok=(mode == "candidate"))
checks = common["Checks"](ev, os.environ)
digest, save, run = common["digest"], common["write_json"], checks.run
info = json.loads((root/"inventory.json").read_text())
for rel, sha in info["sources"].items():
    assert digest(root/rel) == sha, rel
pins = common["PINNED"]
if mode != "candidate":
    versions = run("versions", ["opam","list","--installed","--short","--columns=name,version",*pins], root)
else:
    versions = ev/"versions.log"
    assert json.loads((ev/"versions.json").read_text())["log_sha256"] == digest(versions)
assert dict(row.split() for row in versions.read_text().splitlines() if row.split() and row.split()[0] in pins) == pins
contexts = {}
inventory = {}
summaries = {}
for phase, roots in [("upstream",["PTSrk.Ranks"]),("candidate",info["roots"])]:
    if phase == "candidate" and mode == "upstream":
        continue
    if phase == "upstream" and mode == "candidate":
        prior = json.loads((ev/"pristine.json").read_text())
        assert prior["source_sha256"] == {p:h for p,h in info["sources"].items() if p.startswith("upstream/")}
        assert prior["pristine"] == info["pristine"] and prior["modules"] == info["upstream"]
        contexts[phase] = (ev/"upstream-context.txt").read_bytes()
        for f, h in prior["logs"].items():
            assert digest(ev/f) == h
        inventory[phase] = prior["coverage"]
        continue
    tree, build = root/phase, root/(phase+"-build")
    assert not build.exists()
    targets = [name.rsplit(".",1) for name in roots]
    run(phase+"-build", ["dune","build","--root",tree,"--build-dir",build,"--cache=disabled",
                         "--display=short","--no-buffer","-j","1",*[f"{lib}/{unit}.vo" for lib,unit in targets]], tree)
    libs = sorted(p.name for p in tree.iterdir() if p.is_dir() and (p/"dune").is_file())
    flags = [arg for lib in libs for arg in ("-Q",build/"default"/lib,lib)]
    if phase == "candidate":
        text = run("reports",["rocq","repl","-q","-batch",*flags,"-l",root/"reports.v"],tree).read_text()
        markers = re.findall(r"^BEGIN (\S+)\s*\n(.*?)^END (\S+)\s*$",text,re.M|re.S)
        assert [x for x,_,y in markers if x == y] == info["reports"]
        for name, body, _ in markers:
            body = body.strip()
            summaries[name] = body
            assert body == "Closed under the global context", (name, body)
    raw = run(phase+"-kernel",["rocq","check","-o","-bytecode-compiler","yes",*flags,*roots],tree).read_bytes()
    checked = {x.decode() for x in re.findall(rb"^Checking library: (\S+)",raw,re.M)}
    assert b"Modules were successfully checked" in raw and raw.count(b"CONTEXT SUMMARY") == 1
    assert set(info[phase]) <= checked, sorted(set(info[phase])-checked)
    contexts[phase] = raw[raw.index(b"CONTEXT SUMMARY"):]
    objects = {}
    for entry in re.findall(rb"^\[intern (.+?\.vo) \.\.\.",raw,re.M):
        path = Path(os.fsdecode(entry))
        objects[str(path)] = digest(path)
    assert len(checked) == len(objects), (len(checked), len(objects))
    save(ev/(phase+"-objects.json"),objects)
    inventory[phase] = dict(modules=len(info[phase]),kernel=len(checked))
if mode == "upstream":
    (ev/"upstream-context.txt").write_bytes(contexts["upstream"])
    save(ev/"pristine.json",dict(source_sha256={p:h for p,h in info["sources"].items() if p.startswith("upstream/")},
         pristine=info["pristine"],modules=info["upstream"],coverage=inventory["upstream"],
         logs={p.name:digest(p) for p in sorted(ev.iterdir()) if p.is_file()}))
    sys.exit(0)
assert contexts["upstream"] == contexts["candidate"]
for rel, sha in info["sources"].items():
    assert digest(root/rel) == sha, rel
(ev/"context.txt").write_bytes(contexts["candidate"])
save(ev/"result.json",dict(host=platform.system(),machine=platform.machine(),toolchain=pins,
     coverage=inventory,assumption_reports=summaries,pristine=info["pristine"],context_matches=True,
     context_sha256=digest(ev/"context.txt"),inventory_sha256=digest(root/"inventory.json")))
