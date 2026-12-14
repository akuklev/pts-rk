"""Append the frozen pass units to the accepted local closure, then check every import."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work",type=Path,help="main accepted single-job build")
parser.add_argument("delta",type=Path,help="fresh four-root freeze")
args = parser.parse_args()
work, delta = args.work.resolve(), args.delta.resolve()
package = Path(__file__).resolve().parent
repo = next(p for p in package.parents if (p/".git").exists())
common = runpy.run_path(str(work/"checker.py"))
digest, save = common["digest"], common["write_json"]

def load(p):
    return json.loads(p.read_bytes())

main = load(package.parent/"receipt.json")
old = load(work/"inventory.json")
info = load(delta/"inventory.json")
assert digest(work/"inventory.json") == main["inventory_sha256"]
for src, h in info["sources"].items():
    assert digest(delta/src) == h
shared = set(old["sources"]) & set(info["sources"])
for src in shared - {"reports.v"}:
    assert old["sources"][src] == info["sources"][src]
    assert digest(work/src) == old["sources"][src]
assert set(old["candidate"]) <= set(info["candidate"])
new = sorted(set(info["candidate"])-set(old["candidate"]))
assert new == sorted(info["roots"])
assert all(name.startswith("ManuscriptPricedSubstitution.") for name in new)

ev = work/"delta-evidence"
ev.mkdir()
checks = common["Checks"](ev, os.environ)
tree = work/"candidate"
build = work/"candidate-build"
previous = load(work/"evidence/candidate-objects.json")
def obj(name):
    lib,unit=name.rsplit(".",1)
    return build/"default"/lib/(unit+".vo")
before = {}
for name in old["candidate"]:
    f=obj(name)
    assert digest(f)==previous[str(f)]
    before[name] = f.stat().st_mtime_ns
sources = {}
for name in new:
    lib, unit = name.rsplit(".",1)
    rel=Path("candidate")/lib/(unit+".v")
    assert not (work/rel).exists() and not obj(name).exists()
    assert digest(repo/info["original_paths"][str(rel)])==info["sources"][str(rel)]
    shutil.copyfile(delta/rel,work/rel)
    sources[str(rel)]=digest(work/rel)
targets = [name.rsplit(".",1) for name in new]
checks.run("build",["dune","build","--root",tree,"--build-dir",build,"--cache=disabled","--display=short",
                    "--no-buffer","-j","1",*[lib+"/"+unit+".vo" for lib,unit in targets]],tree)
for name, stamp in before.items():
    f=obj(name)
    assert f.stat().st_mtime_ns==stamp and digest(f)==previous[str(f)], name
reports = sorted(set(info["reports"])-set(old["reports"]) | {"ManuscriptPricedSubstitution.Nesting.edge_key"})
assert set(new) == {name.rsplit(".",1)[0] for name in reports}
probe = ev/"reports.v"
probe.write_text("Require "+" ".join(new)+".\n"+"".join(
    f'Goal True. idtac "BEGIN {r}". Abort.\nPrint Assumptions {r}.\nGoal True. idtac "END {r}". Abort.\n' for r in reports))
flags = [v for lib in sorted(p.name for p in tree.iterdir() if (p/"dune").exists())
         for v in ("-Q",build/"default"/lib,lib)]
log=checks.run("reports",["rocq","repl","-q","-batch",*flags,"-l",probe],tree)
common["coverage"](log,reports)
kernel=checks.run("kernel",["rocq","check","-o","-bytecode-compiler","yes",*flags,*new],tree).read_bytes()
assert b"Modules were successfully checked" in kernel and kernel.count(b"CONTEXT SUMMARY")==1
checked={s.decode() for s in re.findall(rb"^Checking library: (\S+)",kernel,re.M)}
assert set(info["candidate"])<=checked
assert kernel[kernel.index(b"CONTEXT SUMMARY"):] == (work/"evidence/context.txt").read_bytes()
loaded={Path(os.fsdecode(path)):digest(Path(os.fsdecode(path))) for path in re.findall(rb"^\[intern (.+?\.vo) \.\.\.",kernel,re.M)}
assert len(checked)==len(loaded) and all(obj(name) in loaded for name in info["candidate"])
assert all(previous[str(f)]==h for f,h in loaded.items() if str(f) in previous)
save(ev/"objects.json",{str(f):h for f,h in loaded.items()})
summary=dict(roots=new,closed=reports,added_source_sha256=sources,accepted_main=len(before),
     all_prior_object_mtimes_and_hashes_match=True,project_modules=len(info["candidate"]),recursively_checked=len(checked),
     context_matches_pristine=True,context_sha256=main["context_sha256"],main_receipt_sha256=digest(package.parent/"receipt.json"))
save(ev/"result.json",summary)
archive=package/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as t:
    for f in sorted(ev.iterdir()):
        t.add(f,arcname=f.name)
    for rel in sources:
        t.add(work/rel,arcname=rel)
    t.add(delta/"inventory.json",arcname="inventory.json")
with tarfile.open(archive) as t:
    for rel, h in sources.items():
        assert hashlib.sha256(t.extractfile(rel).read()).hexdigest()==h
    for f in sorted(ev.iterdir()):
        assert hashlib.sha256(t.extractfile(f.name).read()).hexdigest()==digest(f)
save(package/"receipt.json",dict(summary,archive_sha256=digest(archive)))
print("PASS",len(new),"new modules",len(reports),"closed",len(checked),"recursive",flush=True)
