"""Rebuild the cut comparison and the literal arithmetic-diagram probes."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[3]
spec = importlib.util.spec_from_file_location("audit", here.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("previous", type=Path, help="accepted pi1-parallel build")
cli.add_argument("--pristine-from", type=Path, help="fresh pristine run from this acceptance")
args = cli.parse_args()
previous = args.previous.resolve()
work = Path(tempfile.mkdtemp(prefix="pi1-comparison.", dir=repo/"_build"))
print(work, flush=True)
fresh = args.pristine_from.resolve() if args.pristine_from else work/"upstream"
if not args.pristine_from:
    fresh.mkdir()
    audit.pristine(repo, fresh)
manifest = json.loads((fresh/"pristine.json").read_text())
context = (fresh/"pristine-context.txt").read_bytes()
assert manifest["revision"] == audit.PRISTINE and manifest["libraries"] == 150
known = set(manifest["objects"].values())
parent = here.parent/"pi1-parallel"
receipt = json.loads((parent/"receipt.json").read_text())
assert receipt["context"] == audit.digest(fresh/"pristine-context.txt") == manifest["context_sha256"]
assert receipt["archive_sha256"] == audit.digest(parent/"evidence.tar.gz")
assert audit.digest(parent/"receipt.json") == audit.digest(previous/"receipt.json")
pin = "Pi1Stages.Boxes.json"
with tarfile.open(parent/"evidence.tar.gz") as arc:
    assert receipt["uncovered"] == 0
    known.update(v["object"] for v in json.load(arc.extractfile("coverage.json")).values())
    assert arc.extractfile(pin).read() == (previous/pin).read_bytes()
argv = json.loads((previous/pin).read_text())["argv"]
rocq = argv[0]
os.environ["OCAMLPATH"] = str(Path(rocq).parents[1]/"lib")
flags = argv[argv.index("-Q"):-1]
ns = "Pi1Comparison"
src = repo/"theories/self_consistency/hw_transfer"/ns
(work/ns).mkdir()
flags.extend(["-Q", str(work/ns), ns])
sources, marked = {}, {}
names = ["Padding", "Removal", "Equation", "Diagram", "Reflection", "Graphs", "StreamTest", "Probe"]
assert set(names) == {p.stem for p in src.glob("*.v")} | {"Probe"}
for unit in names:
    name = ns+"."+unit
    target = work/ns/(unit+".v")
    original = (here if unit=="Probe" else src)/target.name
    shutil.copyfile(original, target)
    log = audit.run(work,name,[rocq,"compile","-q","-w","-overriding-logical-loadpath",*flags,target],repo)
    sources[name] = audit.digest(target)
    assert sources[name] == audit.digest(original)
    count = len(re.findall(r"^Print Assumptions ",target.read_text(),re.M))
    assert count == log.read_text().count("Closed under the global context"), name
    marked[name] = count
maps = {Path(flags[i+1]).resolve():flags[i+2] for i in range(0,len(flags),3)}
roots = set(sources) | {"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"}
for i in range(3):
    log = audit.run(work,"kernel"+str(i),[rocq,"check","-bytecode-compiler","yes","-o",*flags,
        *(s for r in sorted(roots) for s in ("-norec",r))],repo)
    checked, objects, footer = audit.parse_kernel(log)
    assert roots <= checked and footer == context
    coverage = {audit.full_name(p,maps):dict(path=str(p),object=audit.digest(p)) for p in objects}
    assert len(coverage) == len(objects)
    missing = {n for n,v in coverage.items() if n not in checked and v["object"] not in known}
    if not missing:
        break
    roots.update(missing)
else:
    raise RuntimeError(missing)
for n,v in coverage.items():
    v["verification"] = "direct" if n in checked else "inherited-sha256"
audit.write(work/"coverage.json",coverage)
audit.write(work/"sources.json",sources)
members = {p.relative_to(work).as_posix():p for p in [*work.glob("*.json"),*work.glob("*.log"),*work.glob("*/*.v")]}
members.update({"pristine/"+p.name:p for p in [*fresh.glob("*.json"),*fresh.glob("*.log"),fresh/"pristine-context.txt"]})
members["verify.py"] = Path(__file__).resolve()
archive = work/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as arc:
    for name,p in sorted(members.items()):
        arc.add(p,arcname=name)
with tarfile.open(archive) as arc:
    assert len(arc.getnames()) == len(set(arc.getnames())) == len(members)
    for name,p in members.items():
        assert arc.extractfile(name).read() == p.read_bytes()
audit.write(work/"receipt.json",dict(parent=audit.digest(parent/"receipt.json"),pristine=150,
    context=receipt["context"],closed_reports=marked,marked=sum(marked.values()),
    units=names,loaded=len(objects),direct=len(checked),inherited=len(objects)-len(checked),uncovered=0,
    members=len(members),archive_sha256=audit.digest(archive)))
print((work/"receipt.json").read_text(), flush=True)
