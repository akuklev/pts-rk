"""Audit the two subtraction presentations, all-fuel root exclusion, and the compiler macro."""
import argparse
import importlib.util
import json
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
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("theories", type=Path)
args.add_argument("--pristine-from", type=Path, help="a fresh pristine stage for this candidate")
args.add_argument("--wat2wasm", default="wat2wasm")
opt = args.parse_args()
base = opt.theories.resolve()
work = Path(tempfile.mkdtemp(dir=repo/"_build", prefix="direct-subtraction-accept."))
print(work, flush=True)
fresh = opt.pristine_from.resolve() if opt.pristine_from else work/"upstream"
if not opt.pristine_from:
    fresh.mkdir()
    audit.pristine(repo, fresh)
manifest = json.loads((fresh/"pristine.json").read_text())
assert manifest["revision"] == audit.PRISTINE and manifest["libraries"] == 150
assert manifest["context_sha256"] == audit.digest(fresh/"pristine-context.txt")
prior = here.parent/"direct-symbolic"
previous = json.loads((prior/"receipt.json").read_text())
assert audit.digest(prior/"evidence.tar.gz") == previous["archive_sha256"]
assert previous["uncovered"] == 0 and previous["context"] == manifest["context_sha256"]
with tarfile.open(prior/"evidence.tar.gz") as arc:
    known = {v["object"] for v in json.load(arc.extractfile("coverage.json")).values()}
known.update(manifest["objects"].values())

self_dir = base/"self_consistency"
direct = self_dir/"direct_witness"
maps = {base:"PTSrk", base/"NormalizationComplexity":"PTSrk.NormalizationComplexity",
        base/"CombinatoryLogic-rk":"PTSrk.Combinatory", base/"Interpretation_of_R":"Interpretation_of_R",
        base/"self_interpreter":"PTSrk.SelfInterpreter", self_dir:"PTSrk.SelfConsistency",
        direct:"DirectWitness", direct/"binder":"DirectBinder", direct/"admission":"DirectAdmission",
        direct/"binary":"DirectBinary", direct/"word":"DirectWord", direct/"premise":"DirectPremise",
        direct/"algebra":"DirectAlgebra",direct/"loops":"DirectLoops",direct/"symbolic":"DirectSymbolic",direct/"subtraction":"DirectSubtraction"}
flags = [v for path, name in maps.items() for v in ("-Q", str(path), name)]
src = repo/"theories/self_consistency/direct_witness/subtraction"
sources = {}
reports = []
saved = work/"DirectSubtraction"
saved.mkdir()
roots = {"Corelib.ssr.ssrunder","Stdlib.Arith.PeanoNat"}
for p in sorted(src.glob("*.v")):
    reg = direct/"subtraction"/p.name
    assert reg.read_bytes() == p.read_bytes()
    shutil.copyfile(p,saved/p.name)
    name = "DirectSubtraction."+p.stem
    roots.add(name)
    declarations = re.findall(r"^Print Assumptions (\w+)\.$", p.read_text(), re.M)
    assert declarations
    reports.extend(["Require "+name+".", *["Print Assumptions "+name+"."+n+"." for n in declarations]])
    sources[name] = dict(source=audit.digest(p), object=audit.digest(reg.with_suffix(".vo")), reports=declarations)
audit.write(work/"sources.json",sources)
(work/"Reports.v").write_text("\n".join(reports)+"\n")
marked = sum(len(v["reports"]) for v in sources.values())
def compile_file(name):
    return audit.run(work,name,audit.tool("rocq","c","-q",*flags,work/(name+".v")),work)
assert compile_file("Reports").read_text().count("Closed under the global context") == marked
for attempt in range(3):
    log = audit.run(work,f"kernel{attempt}",audit.tool("rocq","check","-bytecode-compiler","yes","-o",*flags,
                    *(part for n in sorted(roots) for part in ("-norec",n))),work)
    checked, objects, context = audit.parse_kernel(log)
    assert roots <= checked
    coverage = {audit.full_name(p,maps):dict(object=audit.digest(p),path=str(p)) for p in objects}
    assert len(coverage) == len(objects)
    missing = {n for n,v in coverage.items() if n not in checked and v["object"] not in known}
    if not missing:
        break
    roots |= missing
else:
    raise RuntimeError(missing)
assert context == (fresh/"pristine-context.txt").read_bytes()
for n,v in coverage.items():
    v["verification"] = "direct" if n in checked else "inherited-sha256"
    assert not any(part in n for part in ("HwConservation","PTSTransfer","FiniteReflection.","DirectRFunctional",
                                           "DirectRRelational","PTSrk.Combinatory.Hilbert"))
assert all(coverage[n]["object"] == v["object"] for n,v in sources.items())
audit.write(work/"coverage.json",coverage)
# Check the library closure of the programs and their typing proofs independently.
constructive_roots = ("DirectSubtraction.Refute","DirectSubtraction.Joined","DirectSubtraction.Macro")
program_log = audit.run(work,"constructive",audit.tool("rocq","check","-bytecode-compiler","yes","-o",*flags,
    *(part for root in constructive_roots for part in ("-norec",root))),work)
program_checked, program_objects, _ = audit.parse_kernel(program_log)
assert set(constructive_roots) <= program_checked
programs = sorted(audit.full_name(p,maps) for p in program_objects)
assert set(programs) <= set(coverage)
assert not any(n.startswith(("PTSrk.Combinatory.", "DirectAlgebra.Rigidity", "DirectAlgebra.Six"))
               for n in programs)
audit.write(work/"constructive-libraries.json",programs)

for f in [here/"Inspect.v",here/"Replay.v",here/"verify.py",
          here.parent/"direct-binary/check.mjs",here.parent/"direct-witness-pilot/emit.ml"]:
    shutil.copyfile(f,work/f.name)
assert compile_file("Inspect").read_text().count("Closed under the global context") == 10
compile_file("Replay")
audit.run(work,"emitter",audit.tool("ocamlopt","-w","-a","-o","emit","pilot.mli","pilot.ml","emit.ml"),work)
wat = repo/"normsubst-typechecker/archive/base255/typechecker.wat"
audit.run(work,"assemble",[opt.wat2wasm,wat,"-o",work/"checker.wasm"],work)
cases = [("one-step-tip",1),("one-step-fork",1),("fold-agreement",1),("fold-wrong-rank",0),
         ("all-addresses",1),("lockstep-positive",1),("lockstep-empty",1),
         ("wrong-fork-at-equality",1),("wrong-empty-after-fuel",1),("wrong-fork-short-operand",1),
         ("matching-empty-control",0),("matching-fork-control",0),("actual-lockstep",1),
         ("wrong-output-control",0),("macro-rank",1),("macro-wrong-rank",0),
         ("macro-source",1),("joined-empty",1),("joined-fork",1),("fusion",1),
         ("positive-zero-fuel",1),("wrong-empty-nonnumeric",1)]
wire = {}
for i,(name,expected) in enumerate(cases):
    file = work/(name+".bin")
    info = audit.run(work,"emit-"+name,[work/"emit",str(i),file],work)
    subject, classifier = map(int,info.read_text().split())
    assert file.stat().st_size == subject+classifier
    result = audit.run(work,"check-"+name,["node",work/"check.mjs",work/"checker.wasm",file,str(expected)],work)
    wire[name] = dict(subject=subject,classifier=classifier,sha256=audit.digest(file),**json.loads(result.read_text()))
for yes,no in [("fold-agreement","fold-wrong-rank"),("actual-lockstep","wrong-output-control"),
               ("macro-rank","macro-wrong-rank")]:
    assert wire[yes]["subject"] == wire[no]["subject"]
audit.write(work/"wire.json",wire)

files = [*saved.glob("*.v"),*work.glob("*.v"),*work.glob("*.bin"),*work.glob("*.json"),*work.glob("*.log"),
         *(work/n for n in ("verify.py","check.mjs","emit.ml","checker.wasm"))]
members = {str(f.relative_to(work)):f for f in files}
members.update({f"upstream/{f.name}":f for f in [*fresh.glob("*.log"),*fresh.glob("*.json"),fresh/"pristine-context.txt"]})
members.update({"typechecker.wat":wat,"dune":src/"dune","predecessor.json":prior/"receipt.json"})
archive = work/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as a:
    for name,p in sorted(members.items()):
        a.add(p,arcname=name)
with tarfile.open(archive) as a:
    assert set(a.getnames()) == set(members)
    for name,p in members.items():
        assert a.extractfile(name).read() == p.read_bytes()
audit.write(work/"receipt.json",dict(units=len(sources),reports=marked,independent_reports=10,
    constructive_libraries=len(programs),direct=len(checked),inherited=len(objects)-len(checked),loaded=len(objects),uncovered=0,pristine=150,
    context=manifest["context_sha256"],wire=wire,predecessor=audit.digest(prior/"receipt.json"),
    archive_sha256=audit.digest(archive),members=len(members),wasm_sha256=audit.digest(work/"checker.wasm")))
for f in (archive,work/"receipt.json"):
    shutil.copyfile(f,here/f.name)
    assert audit.digest(f) == audit.digest(here/f.name)
print("passed",len(sources),marked,len(checked),len(objects),audit.digest(archive),flush=True)
