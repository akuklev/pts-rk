"""Freshly compile the source typing and lookup roots against a fixed snapshot of the Dune dependency graph."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

typing_package = Path(__file__).resolve().parent
package = typing_package
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
build = Path(sys.argv[1]).resolve() / "default"
work = Path(tempfile.mkdtemp(prefix="typing-sites-", dir=sys.argv[2])).resolve()
print(work, flush=True)
source_dir = Path("theories/self_consistency/manuscript_step2/arithmetic_elaboration/source_six")
base = repo / "_build/nov30-typed-terminal-accept"
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
groups = {
    "lookup": ["ContextLookup", "VariableClause", "Predecessors"],
    "lookup/sites": ["LowerSite", "ErasedEdge"],
    "typing": ["PhysicalWrites", "FormationSites", "Faithful", "LambdaDegree", "VariableLift", "ProductLift", "LambdaLift"],
}
reports = ["ContextLookup.equal_contexts", "VariableClause.at_equal_contexts", "Predecessors.older",
           "LowerSite.from_lookup", "ErasedEdge.selected", "PhysicalWrites.write", "FormationSites.product",
           "FormationSites.abstraction", "FormationSites.variable", "Faithful.read", "Faithful.empty",
           "LambdaDegree.construct", "VariableLift.at_formation", "ProductLift.from_code", "LambdaLift.from_body"]
if len(sys.argv) == 4:
    suite = Path(sys.argv[3]).resolve()
    if suite not in {typing_package / "stage/roots.json", typing_package / "generated/roots.json", typing_package / "dispatch/roots.json", typing_package / "rules/roots.json"}:
        raise ValueError("unknown suite")
    config = json.loads(suite.read_bytes())
    groups, reports = config["groups"], config["reports"]
    package = suite.parent

def digest(data):
    return hashlib.sha256(data).hexdigest()
def sha(path):
    return digest(path.read_bytes())
def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")
def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def run(name, cmd):
    cmd = list(map(str, cmd))
    log = work / (name + ".log")
    start = now()
    with log.open("wb") as out:
        rc = subprocess.run(cmd, cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT).returncode
    save(log.with_suffix(".json"), dict(argv=cmd,cwd=str(work),start=start,end=now(),exit=rc,sha256=sha(log)))
    if rc:
        raise RuntimeError(log.read_text()[-2000:])
    return log
def footer(log):
    data = log.read_bytes()
    assert data.count(b"CONTEXT SUMMARY") == 1 and b"Modules were successfully checked" in data
    return data[data.index(b"CONTEXT SUMMARY"):]
names, edges = {}, {}
def library(folder):
    if folder not in names:
        dep, = folder.glob(".*.theory.d")
        dune = (repo / folder.relative_to(build) / "dune").read_text()
        names[folder] = re.search(r"\(rocq\.theory\s+\(name\s+([^\s)]+)", dune)[1]
        for line in dep.read_text().splitlines():
            targets, inputs = line.split(":", 1)
            obj = targets.split()[0]
            if obj.endswith(".vo"):
                deps = [Path(os.path.normpath(folder / p)) for p in inputs.split() if p.endswith(".vo")]
                edges[folder / obj] = [p for p in deps if p.is_relative_to(build)]
    return names[folder]
roots = [build/source_dir/folder/(name+".vo") for folder, units in groups.items() for name in units]
pending = roots.copy()
snapshot = {}
pinned = {}
while pending:
    obj = pending.pop()
    ns = library(obj.parent)
    unit = ns+"."+obj.stem
    if unit in snapshot:
        continue
    dest = work/"libraries"/ns
    dest.mkdir(exist_ok=True, parents=True)
    source = obj.with_suffix(".v")
    assert sha(source) == sha(repo/source.relative_to(build)), source
    snapshot[unit] = dict(source=str(source.relative_to(build)), source_sha256=sha(source), object_sha256=sha(obj))
    pinned[unit] = dest/obj.name
    if obj in roots:
        shutil.copyfile(source,dest/source.name)
    else:
        os.link(obj, pinned[unit])
        assert sha(pinned[unit]) == snapshot[unit]["object_sha256"]
    pending.extend(edges[obj])
flags = [item for ns in sorted(set(names.values())) for item in ("-Q", str(work/"libraries"/ns), ns)]
save(work/"snapshot.json", snapshot)
save(work/"loadpath.json", flags)
for tool, arg in (("rocq","--version"),("dune","--version"),("ocamlc","-version")):
    run(tool, [tool,arg])
units, compiled, normal = [], {}, {}
for obj in roots:
    unit = library(obj.parent)+"."+obj.stem
    units.append(unit)
    source = pinned[unit].with_suffix(".v")
    log = run("compile-"+obj.stem, ["rocq","compile","-q",*flags,source])
    lines = log.read_text().splitlines()
    compiled[unit] = lines.count("Closed under the global context")
    assert compiled[unit]==source.read_text().count("Print Assumptions ") and "Axioms:" not in lines
    normal[unit] = snapshot[unit]["object_sha256"]
probe = work/"Probe.v"
probe.write_text("".join("Require "+n+".\n" for n in units)+"".join(
    "Check "+name+".\nPrint Assumptions "+name+".\n" for name in reports))
log = run("declarations", ["rocq","repl","-batch","-q",*flags,"-l",probe])
assert log.read_text().splitlines().count("Closed under the global context")==len(reports) and "Axioms:" not in log.read_text()
run("pristine-build", ["dune","build","--cache=disabled","--root",base/"upstream-sources",
    "--build-dir",work/"pristine-build","theories/Ranks.vo"])
checker = ["rocq","check","-o","-bytecode-compiler","yes"]
reference = run("pristine", [*checker,"-Q",work/"pristine-build/default/theories","PTSrk","PTSrk.Ranks"])
ref = footer(reference)
assert ref == (base/"pristine-footer.txt").read_bytes()
previous, anchors = set(), {}
previous_packages = [typing_package.parent / name for name in ("", "children", "occurrences", "comparison", "registered/port")]
if package != typing_package:
    previous_packages.extend([typing_package, typing_package/"bounds", typing_package/"joins"])
if package in (typing_package / "generated", typing_package / "dispatch", typing_package / "rules"):
    previous_packages.append(typing_package / "stage")
if package in (typing_package / "dispatch", typing_package / "rules"):
    previous_packages.append(typing_package / "generated")
if package == typing_package / "rules":
    previous_packages.append(typing_package / "dispatch")
for parent in previous_packages:
    receipt_path = parent/"receipt.json"
    if not receipt_path.exists():
        continue
    receipt = json.loads(receipt_path.read_bytes())
    archive = parent/"evidence.tar.gz"
    assert receipt["pristine_footer_sha256"]==digest(ref) and receipt["evidence_sha256"]==sha(archive)
    with tarfile.open(archive) as tar:
        data = tar.extractfile("inputs.json").read()
    assert digest(data)==receipt["inputs_sha256"]
    previous.update(json.loads(data).values())
    anchors[str(receipt_path.relative_to(repo))]=sha(receipt_path)
# The logical module name is embedded in every .vo. A prior digest covers
# precisely that module at the same body; the fresh checker also validates imports.
direct_paths = {pinned[n]:n for n in pinned}
def check(name,needed):
    args = [*checker,*flags,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"]
    for n in sorted(needed):
        args.extend(["-norec",n])
    log = run(name,args)
    assert footer(log)==ref
    body = log.read_text()
    checked = set(re.findall(r"^Checking library: (\S+)",body,re.M))
    paths = [Path(p) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",body,re.M)]
    assert len(paths)==len(set(paths)) and set(needed)<=checked
    return checked,{p:sha(p) for p in paths}
checked, inventory = check("kernel-roots",units)
def logical(p):
    if p in direct_paths:
        return direct_paths[p]
    path = p.relative_to(prefix/"lib/coq")
    if path.parts[0]=="theories":
        return ".".join(("Corelib",*path.with_suffix("").parts[1:]))
    assert path.parts[0]=="user-contrib", p
    return ".".join(path.with_suffix("").parts[1:])
missing = {logical(p) for p,d in inventory.items() if logical(p) not in checked and d not in previous}
if missing:
    checked,inventory = check("kernel-supplement",set(units)|missing)
assert all(logical(p) in checked or d in previous for p,d in inventory.items())
assert all(pinned[u] in inventory for u in units)
assert all(sha(pinned[n])==r["object_sha256"] for n,r in snapshot.items() if n not in units)
save(work/"inputs.json",{str(p):d for p,d in inventory.items()})
save(work/"coverage.json",{logical(p):dict(sha256=d,checked=logical(p) in checked) for p,d in inventory.items()})
save(work/"prior.json",anchors)
archive = package/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as tar:
    for p in sorted(work.iterdir()):
        if p.suffix in {".v",".log",".json"}:
            tar.add(p,arcname=p.name)
    for n in units:
        tar.add(pinned[n].with_suffix(".v"),arcname=snapshot[n]["source"])
    tar.add(Path(__file__),arcname="verify.py")
    if package != typing_package:
        tar.add(suite,arcname="roots.json")
save(package/"receipt.json",dict(work=str(work),sources={u:snapshot[u]["source_sha256"] for u in units},
     normal_objects=normal,probes=reports,reports=compiled,loaded=len(inventory),kernel_checked=len(checked),
     prior_by_digest=sum(logical(p) not in checked for p in inventory),uncovered=0,pristine_checked=len(re.findall(r"^Checking library:",reference.read_text(),re.M)),
     pristine_footer_sha256=digest(ref),snapshot_sha256=sha(work/"snapshot.json"),prior_receipts=anchors,
     inputs_sha256=sha(work/"inputs.json"),driver_sha256=sha(Path(__file__)),evidence_sha256=sha(archive)))
print("PASS",len(checked),len(inventory),flush=True)
