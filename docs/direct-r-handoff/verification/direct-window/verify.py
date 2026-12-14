"""Audit the direct finite interpretation, then extract, decode and check the exported pair."""
import argparse
import hashlib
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
args.add_argument("default", type=Path, help="registered Dune build/default")
args.add_argument("--pristine-from", type=Path)
args.add_argument("--wat2wasm", default="wat2wasm")
opt = args.parse_args()
default = opt.default.resolve()
work = Path(tempfile.mkdtemp(dir=repo/"_build", prefix="direct-window-accept."))
print(work, flush=True)
fresh = opt.pristine_from.resolve() if opt.pristine_from else work/"upstream"
if not opt.pristine_from:
    fresh.mkdir()
    audit.pristine(repo, fresh)
manifest = json.loads((fresh/"pristine.json").read_text())
context = (fresh/"pristine-context.txt").read_bytes()
assert manifest["revision"] == audit.PRISTINE and manifest["libraries"] == 150
assert manifest["context_sha256"] == audit.digest(fresh/"pristine-context.txt")
known = set(manifest["objects"].values())
parents = {}
for group, archive, field, context_field, object_field in [
    ("direct-counted","evidence.tar.gz","archive_sha256","context","object"),
    ("step2-parallel-continuation/paired-writer/binder-final","macos-evidence.tar.gz",
     "evidence_archive_sha256","context_sha256","sha256")]:
    path = here.parent/group
    receipt = json.loads((path/"receipt.json").read_text())
    assert audit.digest(path/archive) == receipt[field] and receipt["uncovered"] == 0
    assert receipt[context_field] == manifest["context_sha256"]
    with tarfile.open(path/archive) as arc:
        coverage = json.load(arc.extractfile("coverage.json"))
    assert len(coverage) == receipt["loaded"]
    known.update(v[object_field] for v in coverage.values())
    parents[group] = audit.digest(path/"receipt.json")
maps = audit.namespaces(repo,default)
flags = audit.flags(maps)
src = repo/"theories/self_consistency/direct_witness/window"
sources = {}
reports = []
saved = work/"source"
roots = {"Corelib.ssr.ssrunder","Stdlib.Arith.PeanoNat"}
for p in sorted(src.rglob("*.v")):
    reg = default/p.relative_to(repo)
    content = p.read_bytes()
    name = maps[reg.parent]+"."+p.stem
    assert reg.read_bytes() == content
    with reg.with_suffix(".glob").open("rb") as glob:
        assert glob.readline().strip() == b"DIGEST "+hashlib.md5(content).hexdigest().encode()
        assert glob.readline().strip() == b"F"+name.encode()
    copy = saved/p.relative_to(src)
    copy.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(p,copy)
    roots.add(name)
    decls = re.findall(r"^Print Assumptions ([\w.]+)\.$",content.decode(),re.M)
    assert decls, name
    reports.extend(["Require "+name+".", *["Print Assumptions "+name+"."+n+"." for n in decls]])
    sources[name] = dict(source=audit.digest(p),object=audit.digest(reg.with_suffix(".vo")),reports=decls)
audit.write(work/"sources.json",sources)
(work/"Reports.v").write_text("\n".join(reports)+"\n")
marked = sum(len(v["reports"]) for v in sources.values())
def compile_file(name):
    return audit.run(work,name,audit.tool("rocq","c","-q","-w","-overriding-logical-loadpath",*flags,
                                         work/(name+".v")),work)
assert compile_file("Reports").read_text().count("Closed under the global context") == marked
for attempt in range(3):
    log = audit.run(work,f"kernel{attempt}",audit.tool("rocq","check","-bytecode-compiler","yes","-o",*flags,
                    *(part for n in sorted(roots) for part in ("-norec",n))),work)
    checked, objects, footer = audit.parse_kernel(log)
    assert roots <= checked
    coverage = {audit.full_name(p,maps):dict(object=audit.digest(p),path=str(p)) for p in objects}
    assert len(coverage) == len(objects)
    missing = {n for n,v in coverage.items() if n not in checked and v["object"] not in known}
    if not missing:
        break
    roots |= missing
else:
    raise RuntimeError(missing)
assert footer == context
for n,v in coverage.items():
    v["verification"] = "direct" if n in checked else "inherited-sha256"
    assert not any(part in n for part in ("HwConservation", "PTSTransfer", "FiniteReflection.",
                                           "DirectRFunctional", "DirectRRelational")), n
assert all(coverage[n]["object"] == v["object"] for n,v in sources.items())
audit.write(work/"coverage.json",coverage)
# Independently load the public algorithm: it accepts data without importing
# the manuscript consistency derivation or the specialization at its graph.
reader_roots = ("DirectWindow.Public","DirectWindow.Rectangle")
reader_log = audit.run(work,"public-reader",audit.tool("rocq","check","-bytecode-compiler","yes","-o",*flags,
    *(part for n in reader_roots for part in ("-norec",n))),work)
reader_checked, reader_objects, _ = audit.parse_kernel(reader_log)
reader_libraries = sorted(audit.full_name(p,maps) for p in reader_objects)
assert set(reader_roots) <= reader_checked and set(reader_libraries) <= set(coverage)
assert not any(n.startswith(("ManuscriptStepTwo.","DirectWindowSource.","ManuscriptOuterPass.")) for n in reader_libraries)
audit.write(work/"public-reader-libraries.json",reader_libraries)
for f in [here/"Inspect.v",here/"Counts.v",here/"Wire.v",here/"verify.py",
          here.parent/"direct-binary/check.mjs",here.parent/"direct-witness-pilot/emit.ml"]:
    shutil.copyfile(f,work/f.name)
independent = (work/"Inspect.v").read_text().count("Print Assumptions ")
assert compile_file("Inspect").read_text().count("Closed under the global context") == independent
counts = compile_file("Counts").read_text()
assert all(x in counts for x in ("261055413","26105861"))
compile_file("Wire")
audit.run(work,"emitter",audit.tool("ocamlopt","-w","-a","-o","emit","pilot.mli","pilot.ml","emit.ml"),work)
wat = repo/"normsubst-typechecker/archive/base255/typechecker.wat"
audit.run(work,"assemble",[opt.wat2wasm,wat,"-o",work/"checker.wasm"],work)
cases = ["fold","fold-wrong-rank","upper","upper-negative","interior","interior-negative",
         "source-example","source-wrong-type","cycle","cycle-wrong-type",
         "witness","wrong-query","formation","wrong-rank","open-query","open-as-ordered",
         "conditional-proof-query","cyclic-proof-query"]
wire = {}
for i,name in enumerate(cases):
    file = work/(name+".bin")
    info = audit.run(work,"emit-"+name,[work/"emit",str(i),file],work)
    subject, classifier = map(int,info.read_text().split())
    assert file.stat().st_size == subject+classifier
    result = audit.run(work,"check-"+name,["node",work/"check.mjs",work/"checker.wasm",file,str(1-i%2)],work)
    wire[name] = dict(subject=subject,classifier=classifier,sha256=audit.digest(file),**json.loads(result.read_text()))
    if i%2:
        size = wire[cases[i-1]]["subject"]
        assert size == subject and file.read_bytes()[:size] == (work/(cases[i-1]+".bin")).read_bytes()[:size]
audit.write(work/"wire.json",wire)
pair = (work/"witness.bin").read_bytes()
split = wire["witness"]["subject"]
assert pair[split:] == (work/"formation.bin").read_bytes()[:wire["formation"]["subject"]]
(work/"t.bin").write_bytes(pair[:split])
(work/"K.bin").write_bytes(pair[split:])
standalone = {n:audit.digest(work/n) for n in ("t.bin","K.bin","witness.bin")}
files = [*saved.rglob("*.v"),*work.glob("*.v"),*work.glob("*.bin"),*work.glob("*.json"),*work.glob("*.log"),
         *(work/n for n in ("verify.py","check.mjs","emit.ml","checker.wasm"))]
members = {str(f.relative_to(work)):f for f in files}
members.update({f"upstream/{f.name}":f for f in [*fresh.glob("*.log"),*fresh.glob("*.json"),fresh/"pristine-context.txt"]})
members.update({str(f.relative_to(src)):f for f in src.rglob("dune")})
members["typechecker.wat"] = wat
archive = work/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as arc:
    for name,p in sorted(members.items()):
        arc.add(p,arcname=name)
with tarfile.open(archive) as arc:
    assert set(arc.getnames()) == set(members)
    for name,p in members.items():
        assert arc.extractfile(name).read() == p.read_bytes()
audit.write(work/"receipt.json",dict(units=len(sources),reports=marked,independent_reports=independent,
    public_reader_libraries=len(reader_libraries),direct=len(checked),inherited=len(objects)-len(checked),loaded=len(objects),uncovered=0,pristine=150,
    context=manifest["context_sha256"],wire=wire,parents=parents,artifacts=standalone,
    archive_sha256=audit.digest(archive),members=len(members),wasm_sha256=audit.digest(work/"checker.wasm")))
for f in (archive,work/"receipt.json",*(work/n for n in standalone)):
    shutil.copyfile(f,here/f.name)
    assert audit.digest(f) == audit.digest(here/f.name)
print("passed",len(sources),marked,len(checked),len(objects),standalone,flush=True)
