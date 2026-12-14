"""Check the staged manuscript and registered direct libraries on their own loadpaths."""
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
spec = importlib.util.spec_from_file_location("audit", here.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("manuscript", type=Path, help="accepted finite-reflection build directory")
cli.add_argument("registered", type=Path, help="direct Dune build/default")
cli.add_argument("cut_objects", type=Path, help="directory with the accepted CutTransfer objects")
cli.add_argument("--track", choices=("direct","arithmetic"), required=True)
cli.add_argument("--equality-objects",type=Path)
cli.add_argument("--pristine-from", type=Path, help="fresh pristine run for this acceptance")
args = cli.parse_args()
work = Path(tempfile.mkdtemp(dir=repo/"_build", prefix="constructive-"+args.track+"."))
print(work, flush=True)
fresh = args.pristine_from.resolve() if args.pristine_from else work/"upstream"
if not args.pristine_from:
    fresh.mkdir()
    audit.pristine(repo, fresh)
manifest = json.loads((fresh/"pristine.json").read_text())
context = (fresh/"pristine-context.txt").read_bytes()
assert manifest["revision"] == audit.PRISTINE and manifest["libraries"] == 150
assert manifest["context_sha256"] == audit.digest(fresh/"pristine-context.txt")
prefix = args.manuscript.resolve()
assert audit.digest(prefix/"receipt.json") == audit.digest(here.parent/"finite-reflection/receipt.json")
argv = json.loads((prefix/"FiniteReflection.Use.json").read_text())["argv"]
rocq = argv[0]
os.environ["OCAMLPATH"] = str(Path(rocq).parents[1]/"lib")
base = repo/"theories/self_consistency"
summary = {}
files = []
previous = here.parent/"diagram-goals"
receipt = json.loads((previous/"receipt.json").read_text())
assert receipt["context"] == manifest["context_sha256"]
assert audit.digest(previous/"evidence.tar.gz") == receipt["archive_sha256"]
known = set(manifest["objects"].values())
with tarfile.open(previous/"evidence.tar.gz") as arc:
    for track in receipt["tracks"]:
        assert receipt["tracks"][track]["uncovered"] == 0
        known.update(v["object"] for v in json.load(arc.extractfile(track+".coverage.json")).values())
outer = here.parent/"step2-parallel-continuation/outer-positive-pass"
extra = json.loads((outer/"receipt.json").read_text())
assert extra["context_sha256"] == manifest["context_sha256"] and extra["uncovered"] == 0
assert audit.digest(outer/"macos-evidence.tar.gz") == extra["evidence_archive_sha256"]
with tarfile.open(outer/"macos-evidence.tar.gz") as arc:
    known.update(v["sha256"] for v in json.load(arc.extractfile("coverage.json")).values())
tracks = {
    "direct": ("DirectConstructiveWindow",base/"direct_witness/constructive_window",
               ["Reading","Cover","Bounded","Rules","Search","Endpoint"]),
    "arithmetic": ("FiniteArithmetic",base/"hw_transfer/FiniteArithmetic",
               ["Atoms","Quantifiers","GraphTable","Boundary","LevelTwo","GuardedUse","TowerGuard","UniversalOrder","Checker","ZeroGraphs","Addition"]),
}
for namespace,sources,units in [tracks[args.track]]:
    dest = work/namespace
    dest.mkdir()
    if namespace == "FiniteArithmetic":
        theories = args.registered.resolve()/"theories"
        flags = argv[3:-1] + ["-Q",theories/"NormalizationComplexity","PTSrk.NormalizationComplexity",
            "-Q",theories/"CombinatoryLogic-rk","PTSrk.Combinatory",
            "-Q",args.cut_objects.resolve(),"CutTransfer","-Q",args.equality_objects.resolve(),"EqualityPatterns"]
    else:
        maps = audit.namespaces(repo, args.registered.resolve())
        flags = audit.flags({p: ns for p, ns in maps.items() if ns != namespace})
    flags = list(map(str, flags)) + ["-Q", str(dest), namespace]
    maps = {Path(flags[i+1]):flags[i+2] for i in range(0,len(flags),3)}
    roots = {"Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder"}
    reports = 0
    inputs = [sources/(unit+".v") for unit in units]

    inputs.append(here/("ArithmeticStatement.v" if namespace == "FiniteArithmetic" else "DirectStatement.v"))
    for src in inputs:
        target = dest/src.name
        shutil.copyfile(src, target)
        module = namespace+"."+src.stem
        log = audit.run(work, module, [rocq,"compile","-q","-w","-overriding-logical-loadpath",
                                      *flags,target], repo)
        marked = len(re.findall(r"^Print Assumptions ", src.read_text(), re.M))
        assert marked and log.read_text().count("Closed under the global context") == marked
        reports += marked
        roots.add(module)
        files.append(target)
    if args.track == "direct":
        registered_focus = next(path for path,n in audit.namespaces(repo,args.registered.resolve()).items() if n==namespace)
        for unit in units:
            assert audit.digest(registered_focus/(unit+".v"))==audit.digest(dest/(unit+".v"))
    for attempt in range(3):
        log = audit.run(work,namespace+".kernel"+str(attempt),[rocq,"check","-bytecode-compiler","yes",
            "-o",*flags,*(s for r in sorted(roots) for s in ("-norec",r))],repo)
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
    audit.write(work/(namespace+".coverage.json"),coverage)
    summary[namespace] = dict(reports=reports, loaded=len(objects),direct=len(checked),
        inherited=len(objects)-len(checked),uncovered=0,parent_sha256=audit.digest(previous/"receipt.json"),outer_sha256=audit.digest(outer/"receipt.json"))
files.extend(sorted(work.glob("*.log")))
files.extend(sorted(work.glob("*.json")))
files.extend(sorted(fresh.glob("*.log")))
files.extend(sorted(fresh.glob("*.json")))
files.extend([fresh/"pristine-context.txt",Path(__file__).resolve()])
archive = work/"evidence.tar.gz"
def member(path):
    if path == Path(__file__).resolve():
        return "verify.py"
    if path.is_relative_to(fresh):
        return "pristine/"+path.name
    return str(path.relative_to(work))
with tarfile.open(archive,"w:gz") as arc:
    for p in files:
        arc.add(p,arcname=member(p))
with tarfile.open(archive) as arc:
    for p in files:
        assert arc.extractfile(member(p)).read() == p.read_bytes()
audit.write(work/"receipt.json",dict(tracks=summary,pristine=150,context=manifest["context_sha256"],
    archive_sha256=audit.digest(archive),members=len(files)))
print((work/"receipt.json").read_text())
