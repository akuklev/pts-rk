"""Rebuild the cut-separation and diagram-transfer sources and audit the complete closure."""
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
cli.add_argument("previous", type=Path, help="accepted pi1-comparison build directory")
cli.add_argument("hw", type=Path, help="source directory of the pinned optional Hw bundle")
cli.add_argument("--pristine-from", type=Path, help="fresh pristine run from this acceptance")
cli.add_argument("--generated", type=Path, help="directory of compiled generated Hw proofs with their pinned sources")
cli.add_argument("--focus", nargs="+", help="check the requested roots and their dependencies during development")
args = cli.parse_args()
previous = args.previous.resolve()
work = Path(tempfile.mkdtemp(prefix="pi1-limits.", dir=repo/"_build"))
print(work, flush=True)
fresh = args.pristine_from.resolve() if args.pristine_from else work/"upstream"
if not args.pristine_from:
    fresh.mkdir()
    audit.pristine(repo, fresh)
manifest = json.loads((fresh/"pristine.json").read_text())
context = (fresh/"pristine-context.txt").read_bytes()
assert manifest["revision"] == audit.PRISTINE and manifest["libraries"] == 150
known = set(manifest["objects"].values())
parent = here.parent/"pi1-comparison"
receipt = json.loads((parent/"receipt.json").read_text())
assert receipt["context"] == audit.digest(fresh/"pristine-context.txt") == manifest["context_sha256"]
assert receipt["archive_sha256"] == audit.digest(parent/"evidence.tar.gz")
assert audit.digest(parent/"receipt.json") == audit.digest(previous/"receipt.json")
with tarfile.open(parent/"evidence.tar.gz") as arc:
    assert receipt["uncovered"] == 0
    known.update(v["object"] for v in json.load(arc.extractfile("coverage.json")).values())
    pin = "Pi1Comparison.Probe.json"
    assert arc.extractfile(pin).read() == (previous/pin).read_bytes()
argv = json.loads((previous/pin).read_text())["argv"]
rocq = argv[0]
os.environ["OCAMLPATH"] = str(Path(rocq).parents[1]/"lib")
flags = argv[argv.index("-Q"):-1]
# The older probe registered two overlapping normalization directories. Use
# the complete registration after checking every object in the smaller one.
normalization = [i for i in range(0, len(flags), 3) if flags[i+2] == "PTSrk.NormalizationComplexity"]
if len(normalization) == 2:
    small, full = sorted(normalization, key=lambda i: len(list(Path(flags[i+1]).glob("*.vo"))))
    for obj in Path(flags[small+1]).glob("*.vo"):
        assert audit.digest(obj) == audit.digest(Path(flags[full+1])/obj.name)
    del flags[small:small+3]
if args.generated:
    generated = args.generated.resolve()
    for obj in sorted(generated.glob("*.vo")):
        src = obj.with_suffix(".v")
        assert audit.digest(src) == audit.digest(args.hw/"generated"/src.name), src
    flags.extend(["-Q", str(generated), "Hw.generated"])
hw_old = [Path(flags[i+1]) for i in range(0,len(flags),3) if flags[i+2] == "Hw"]
base = repo/"theories/self_consistency/hw_transfer"
dirs = {"Pi1Limits":base/"Pi1Limits", "Pi1LimitsProbe":here}
for ns in ["Hw",*dirs]:
    (work/ns).mkdir()
    flags.extend(["-Q", str(work/ns), ns])
sources = {}
marked = {}
files = {(ns,p.stem):p for ns,src in dirs.items() for p in src.glob("*.v")}

def compile_unit(ns, unit):
    name = ns+"."+unit
    if name in sources:
        return
    if ns == "Hw":
        if any((d/(unit+".vo")).exists() for d in hw_old):
            return
        src = args.hw/(unit+".v")
    else:
        src = files[(ns,unit)]
    source = src.read_text()
    for prefix, names in re.findall(r'From\s+([\w.]+)\s+Require\s+(?:Import\s+|Export\s+)?([\w\s]+)\.',source):
        if prefix == "Hw" or prefix in dirs:
            for dep in names.split():
                compile_unit(prefix, dep)
    target = work/ns/src.name
    shutil.copyfile(src,target)
    log = audit.run(work,name,[rocq,"compile","-q","-w","-overriding-logical-loadpath",*flags,target],repo)
    sources[name] = audit.digest(target)
    count = len(re.findall(r"^Print Assumptions ",source,re.M))
    if ns != "Hw":
        assert count == log.read_text().count("Closed under the global context"), name
        marked[name] = count

for ns,unit in sorted(files):
    if args.focus is None or ns+"."+unit in args.focus:
        compile_unit(ns,unit)
if args.focus:
    files = {key:path for key,path in files.items() if ".".join(key) in sources}
assert all(sources[ns+"."+u] == audit.digest(p) for (ns,u),p in files.items())
assert args.focus or len(files) == sum(len(list(d.glob("*.v"))) for d in dirs.values())
maps = {Path(flags[i+1]).resolve():flags[i+2] for i in range(0,len(flags),3)}
roots = set(sources) | {"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"}
for i in range(3):
    log = audit.run(work,"joint.kernel"+str(i),[rocq,"check","-bytecode-compiler","yes","-o",*flags,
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
    units={ns:sum(p==ns for p,u in files) for ns in dirs},
    loaded=len(objects),direct=len(checked),inherited=len(objects)-len(checked),uncovered=0,
    members=len(members),archive_sha256=audit.digest(archive)))
print((work/"receipt.json").read_text(), flush=True)
