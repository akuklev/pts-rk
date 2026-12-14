"""Verify the compact binary classifier, parser, and dependent second use in Rocq and stock Wasm."""
import argparse
import importlib.util
import json
import re
from pathlib import Path
import shutil
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[3]
spec = importlib.util.spec_from_file_location("audit", here.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("theories", type=Path, help="registered Dune build/default/theories")
args.add_argument("--pristine-from", type=Path, help="freshly completed pristine stage from this run")
args.add_argument("--wat2wasm", default="wat2wasm")
opt = args.parse_args()
base = opt.theories.resolve()
pilot = here.parent/"direct-witness-pilot"
src = repo/"theories/self_consistency/direct_witness/binary"
work = Path(tempfile.mkdtemp(dir=repo/"_build", prefix="direct-binary-accept."))
print(work, flush=True)
fresh = opt.pristine_from.resolve() if opt.pristine_from else work/"upstream"
if not opt.pristine_from:
    fresh.mkdir()
    audit.pristine(repo, fresh)
manifest = json.loads((fresh/"pristine.json").read_text())
assert manifest["revision"] == audit.PRISTINE and manifest["libraries"] == 150
assert manifest["context_sha256"] == audit.digest(fresh/"pristine-context.txt")
prior = here.parent/"direct-admission"
prev = json.loads((prior/"receipt.json").read_text())
assert prev["context"] == manifest["context_sha256"] and prev["uncovered"] == 0
assert audit.digest(prior/"evidence.tar.gz") == prev["archive_sha256"]
with tarfile.open(prior/"evidence.tar.gz") as arc:
    accepted = {v["object"] for v in json.load(arc.extractfile("coverage.json")).values()}
accepted.update(manifest["objects"].values())
dest = work/"DirectBinary"
dest.mkdir()
maps = {base:"PTSrk", base/"NormalizationComplexity":"PTSrk.NormalizationComplexity",
        base/"CombinatoryLogic-rk":"PTSrk.Combinatory", base/"Interpretation_of_R":"Interpretation_of_R",
        base/"self_interpreter":"PTSrk.SelfInterpreter", base/"self_consistency":"PTSrk.SelfConsistency",
        base/"self_consistency/direct_witness":"DirectWitness",
        base/"self_consistency/direct_witness/binder":"DirectBinder",
        base/"self_consistency/direct_witness/admission":"DirectAdmission",
        base/"self_consistency/direct_witness/binary":"DirectBinary"}
flags = [x for path,name in maps.items() for x in ("-Q",str(path),name)]
units = sorted(p.stem for p in src.glob("*.v"))
registered = base/"self_consistency/direct_witness/binary"
roots = {"Corelib.ssr.ssrunder","Stdlib.Arith.PeanoNat"}
sources = {}
requests = []
for unit in units:
    local = dest/(unit+".v")
    shutil.copyfile(src/local.name, local)
    name = "DirectBinary."+unit
    assert audit.digest(registered/local.name) == audit.digest(local)
    declarations = re.findall(r"^Print Assumptions (\w+)\.$",local.read_text(),re.M)
    assert declarations
    requests += ["Require "+name+".", *["Print Assumptions "+name+"."+n+"." for n in declarations]]
    sources[name] = dict(source=audit.digest(local),object=audit.digest(registered/(unit+".vo")),reports=len(declarations))
    roots.add(name)
(work/"Reports.v").write_text("\n".join(requests)+"\n")
log = audit.run(work,"reports",audit.tool("rocq","c","-q",*flags,work/"Reports.v"),work)
assert log.read_text().count("Closed under the global context") == sum(v["reports"] for v in sources.values())
audit.write(work/"sources.json",sources)
for attempt in range(3):
    log = audit.run(work,f"kernel{attempt}",audit.tool("rocq","check","-bytecode-compiler","yes","-o",*flags,
                    *(x for r in sorted(roots) for x in ("-norec",r))),work)
    checked, objects, context = audit.parse_kernel(log)
    assert roots <= checked
    coverage = {audit.full_name(p,maps):dict(object=audit.digest(p),path=str(p)) for p in objects}
    assert len(coverage) == len(objects)
    missing = {n for n,v in coverage.items() if n not in checked and v["object"] not in accepted}
    if not missing:
        break
    roots |= missing
else:
    raise RuntimeError(missing)
assert context == (fresh/"pristine-context.txt").read_bytes()
for n,v in coverage.items():
    v["verification"] = "direct" if n in checked else "inherited-sha256"
audit.write(work/"coverage.json",coverage)

# Record dependency names as well as hashes so the route can be inspected.
exclusions = ("HwConservation", "PTSTransfer", "FiniteReflection.", "DirectRFunctional",
              "DirectRRelational", "PTS.Hilbert", "PTSrk.Combinatory.Hilbert")
for n in coverage:
    assert not any(part in n for part in exclusions), n

for name in ("Replay.v","Inspect.v","measure.ml","emit.ml","check.mjs","verify.py"):
    origin = pilot if name == "emit.ml" else here
    shutil.copyfile(origin/name,work/name)
inspected = audit.run(work,"inspect",audit.tool("rocq","c","-q",*flags,work/"Inspect.v"),work)
assert inspected.read_text().count("Closed under the global context") == 5
audit.run(work,"extract",audit.tool("rocq","c","-q",*flags,work/"Replay.v"),work)
audit.run(work,"ocaml",audit.tool("ocamlopt","-w","-a","-o","emit","pilot.mli","pilot.ml","emit.ml"),work)
audit.run(work,"build-measure",audit.tool("ocamlopt","-w","-a","-o","measure","pilot.cmx","measure.ml"),work)
stats = json.loads(audit.run(work,"measure",[work/"measure"],work).read_text())
assert stats["bottom_exact"] and stats["proof_exact"] and stats["parsed"]
assert stats["source_checked"] and stats["output_checked"] and stats["identity_bits"] == 1091
assert stats["bottom_entries"] == stats["proof_entries"] == 45757
wat = repo/"normsubst-typechecker/archive/base255/typechecker.wat"
audit.run(work,"assemble",[opt.wat2wasm,wat,"-o",work/"checker.wasm"],work)
cases = ["full-bottom","full-wrong-rank","full-proof","second-reader","second-written","second-expected","second-different","dependent-use","wrong-dependent-use","binary-number"]
wire = {}
for i,name in enumerate(cases):
    file = work/(name+".bin")
    info = audit.run(work,"emit-"+name,[work/"emit",str(i),file],work)
    sizes = [int(x) for x in info.read_text().split()]
    assert len(sizes) == 2 and sum(sizes) == file.stat().st_size
    log = audit.run(work,"replay-"+name,["node",work/"check.mjs",work/"checker.wasm",file,
                                         str(int(i not in (1,8))),*([str(sizes[0])] if i in (4,5,6) else [])],work)
    wire[name] = dict(subject=sizes[0],classifier=sizes[1],sha256=audit.digest(file),**json.loads(log.read_text()))
assert wire["second-written"]["normal"] == wire["second-expected"]["normal"]
assert wire["second-written"]["normal"] != wire["second-different"]["normal"]
assert wire["second-written"]["sha256"] != wire["second-expected"]["sha256"]
assert wire["full-proof"]["sha256"] != wire["full-bottom"]["sha256"]
audit.write(work/"wire.json",wire)
files = [*work.glob("*.log"),*work.glob("*.json"),*dest.glob("*.v"),*work.glob("*.bin"),
         *(work/n for n in ("Reports.v","Inspect.v","measure.ml","Replay.v","emit.ml","check.mjs","checker.wasm","verify.py"))]
entries = {str(f.relative_to(work)):f for f in files}
for f in [*fresh.glob("*.log"),*fresh.glob("*.json"),fresh/"pristine-context.txt"]:
    entries["upstream/"+f.name] = f
entries["typechecker.wat"] = wat
entries["dune"] = src/"dune"
entries["predecessor.json"] = prior/"receipt.json"
assert all(coverage[n]["object"] == v["object"] for n,v in sources.items())
archive = work/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as a:
    for name,p in sorted(entries.items()):
        a.add(p,arcname=name)
with tarfile.open(archive) as a:
    assert set(a.getnames()) == set(entries)
    for name,p in entries.items():
        assert a.extractfile(name).read() == p.read_bytes()
receipt = dict(units=len(units),reports=sum(v["reports"] for v in sources.values()),loaded=len(objects),
               direct=len(checked),inherited=len(objects)-len(checked),uncovered=0,pristine=150,independent_reports=5,diagnostics=stats,
               predecessor=audit.digest(prior/"receipt.json"),context=manifest["context_sha256"],archive_sha256=audit.digest(archive),members=len(entries),
               wat_sha256=audit.digest(wat),wasm_sha256=audit.digest(work/"checker.wasm"),wire=wire)
audit.write(work/"receipt.json",receipt)
for f in (archive,work/"receipt.json"):
    shutil.copyfile(f,here/f.name)
    assert audit.digest(here/f.name) == audit.digest(f)
print("passed",len(units),receipt["reports"],len(objects),len(checked),receipt["archive_sha256"],flush=True)
