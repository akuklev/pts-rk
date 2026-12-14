"""Fresh optional-Hw and registered PTS checks with separate loadpaths."""
import argparse
import importlib.util
import json
import os
import re
import shutil
import tarfile
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parents[3]
base = repo / "theories/self_consistency"
spec = importlib.util.spec_from_file_location("audit", here.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("arithmetic", type=Path, help="verified constructive-window arithmetic build")
cli.add_argument("registered", type=Path, help="registered Dune build/default")
cli.add_argument("hw_sources", type=Path, help="original Hw repository/rocq from the bundle")
cli.add_argument("--pristine-from", type=Path, help="fresh pristine run from this acceptance")
args = cli.parse_args()
arithmetic = args.arithmetic.resolve()
registered = args.registered.resolve()
hw = args.hw_sources.resolve()
work = Path(tempfile.mkdtemp(prefix="pi1-accept.", dir=repo/"_build"))
print(work, flush=True)
fresh = args.pristine_from.resolve() if args.pristine_from else work/"upstream"
if not args.pristine_from:
    fresh.mkdir()
    audit.pristine(repo, fresh)
manifest = json.loads((fresh/"pristine.json").read_text())
context = (fresh/"pristine-context.txt").read_bytes()
assert manifest["revision"] == audit.PRISTINE and manifest["libraries"] == 150
assert manifest["context_sha256"] == audit.digest(fresh/"pristine-context.txt")
known = set(manifest["objects"].values())
parents = {}
for track, namespace in [("arithmetic","FiniteArithmetic"), ("direct","DirectConstructiveWindow")]:
    parent = here.parent/"constructive-window"/track
    receipt = json.loads((parent/"receipt.json").read_text())
    assert receipt["context"] == manifest["context_sha256"] and receipt["tracks"][namespace]["uncovered"] == 0
    assert receipt["archive_sha256"] == audit.digest(parent/"evidence.tar.gz")
    with tarfile.open(parent/"evidence.tar.gz") as arc:
        known.update(v["object"] for v in json.load(arc.extractfile(namespace+".coverage.json")).values())
    parents[track] = audit.digest(parent/"receipt.json")
assert audit.digest(arithmetic/"receipt.json") == parents["arithmetic"]
argv = json.loads((arithmetic/"FiniteArithmetic.UniversalOrder.json").read_text())["argv"]
rocq = argv[0]
os.environ["OCAMLPATH"] = str(Path(rocq).parents[1]/"lib")
flags = argv[argv.index("-Q"):-1]
paths = {flags[i+2]:Path(flags[i+1]) for i in range(0,len(flags),3)}
for ns in ["Hw","OrderReflection","Pi1Reflection","Pi1Probe","DirectProbe"]:
    (work/ns).mkdir()
flags = flags + ["-Q",str(work/"Hw"),"Hw"]
counts = {}
sources = {}
known_hw = paths["Hw"]
def compile_one(src, namespace, flags, report=True):
    target = work/namespace/src.name
    shutil.copyfile(src,target)
    key = namespace+"."+src.stem
    log = audit.run(work,key,[rocq,"compile","-q","-w","-overriding-logical-loadpath",*flags,target],repo)
    sources[key] = audit.digest(target)
    if report:
        expected = len(re.findall(r"^Print Assumptions ",src.read_text(),re.M))
        assert expected > 0 and log.read_text().count("Closed under the global context")==expected
        counts[key] = expected

def dependencies(src):
    for line in re.findall(r'From\s+Hw\s+Require\s+(?:Import\s+|Export\s+)?([\w\s]+)\.',src.read_text()):
        yield from line.split()

def build_hw(unit):
    if (known_hw/(unit+".vo")).exists() or (work/"Hw"/(unit+".vo")).exists():
        return
    src = hw/(unit+".v")
    for dep in dependencies(src):
        build_hw(dep)
    compile_one(src,"Hw",flags,report=False)

tracks = {
    "OrderReflection":["FiniteRanks","Matrix","OrderRules","Diagrams","Derivation","Converse"],
    "Pi1Reflection":["Predicate","Equations","Towers","StandardPart","Obstruction","Ordinary","Guard","DiagramMatrix","GuardedDiagram","Motive"]
}
for ns,units in tracks.items():
    for unit in units:
        for dep in dependencies(base/"hw_transfer"/ns/(unit+".v")):
            build_hw(dep)

for ns in [*tracks,"Pi1Probe"]:
    flags.extend(["-Q",str(work/ns),ns])
for ns,units in tracks.items():
    for unit in units:
        compile_one(base/"hw_transfer"/ns/(unit+".v"),ns,flags)
for unit in ["OrderProbe","TransferProbe"]:
    compile_one(here/(unit+".v"),"Pi1Probe",flags)

def check(track, flags, roots):
    maps = {Path(flags[i+1]).resolve():flags[i+2] for i in range(0,len(flags),3)}
    roots = set(roots) | {"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"}
    for index in range(3):
        log = audit.run(work,track+".kernel"+str(index),[rocq,"check","-bytecode-compiler","yes","-o",
            *flags,*(s for r in sorted(roots) for s in ("-norec",r))],repo)
        checked, objects, footer = audit.parse_kernel(log)
        assert roots <= checked and footer == context
        coverage = {audit.full_name(p,maps):dict(path=str(p),object=audit.digest(p)) for p in objects}
        assert len(coverage)==len(objects)
        missing = {n for n,item in coverage.items() if n not in checked and item["object"] not in known}
        if not missing:
            break
        roots.update(missing)
    else:
        raise RuntimeError(missing)
    for n,item in coverage.items():
        item["verification"] = "direct" if n in checked else "inherited-sha256"
    audit.write(work/(track+".coverage.json"),coverage)
    return dict(loaded=len(objects),direct=len(checked),inherited=len(objects)-len(checked),uncovered=0)

summary = {"arithmetic":check("arithmetic",flags,sources)}
maps = audit.namespaces(repo,registered)
direct_flags = audit.flags({p:ns for p,ns in maps.items() if ns!="DirectCutReading"})
direct_src = base/"direct_witness/cut_reading/Counterlabel.v"
registered_src = registered/direct_src.relative_to(repo)
assert registered_src.read_bytes()==direct_src.read_bytes()
(work/"DirectCutReading").mkdir()
direct_flags.extend(["-Q",work/"DirectCutReading","DirectCutReading","-Q",work/"DirectProbe","DirectProbe"])
compile_one(direct_src.with_name("Reading.v"),"DirectCutReading",direct_flags)
compile_one(direct_src,"DirectCutReading",direct_flags)
compile_one(here/"DirectProbe.v","DirectProbe",direct_flags)
summary["direct"] = check("direct",direct_flags,["DirectCutReading.Reading","DirectCutReading.Counterlabel","DirectProbe.DirectProbe"])

audit.write(work/"sources.json",sources)
files = sorted([*work.glob("*.json"),*work.glob("*.log"),*work.glob("*/*.v")])
files += sorted([*fresh.glob("*.log"),*fresh.glob("*.json"),fresh/"pristine-context.txt"])
files.append(Path(__file__).resolve())
def name(p):
    if p==Path(__file__).resolve():
        return "verify.py"
    if p.is_relative_to(fresh):
        return "pristine/"+p.name
    return str(p.relative_to(work))
archive = work/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as arc:
    for p in files:
        arc.add(p,arcname=name(p))
with tarfile.open(archive) as arc:
    assert len(arc.getnames())==len(set(arc.getnames()))==len(files)
    for p in files:
        assert arc.extractfile(name(p)).read()==p.read_bytes()
audit.write(work/"receipt.json",dict(tracks=summary,parents=parents,pristine=150,
    context=manifest["context_sha256"],closed_reports=counts,marked=sum(counts.values()),
    additional_bundle_units=sum(n.startswith("Hw.") for n in sources),members=len(files),
    archive_sha256=audit.digest(archive)))
print((work/"receipt.json").read_text(),flush=True)
