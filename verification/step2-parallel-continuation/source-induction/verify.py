"""Replay in a fresh directory with the installed libraries of the starting receipt."""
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

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
work = Path(tempfile.mkdtemp(prefix="accept-", dir=sys.argv[1]))
print(work, flush=True)
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
args = json.loads((here/"loadpath.json").read_text())
args = [x.replace("/Users/akuklev/air/pts-rk", str(repo)).replace(
    "/Users/akuklev/.local/share/pts-rk-ci/opam/pts-rk-ci", str(prefix)) for x in args]
names = ["SourceLengths", "PacketSchedule", "LiteralChildren", "Assembler", "OriginalPackets",
         "PacketRows", "RuleAssembly", "ArchiveRules", "ApplicationRule", "SortRows",
         "ProductRule", "LambdaRule", "BetaRule", "VariableEdge", "VariableContext", "VariableSuffix",
         "VariableTrace", "VariableFormation", "VariableRule", "ApplicationEqualityRows",
         "ApplicationEqualityTransport", "ApplicationEquality", "BinderSite", "Certificate"]
sources = repo/"theories/self_consistency/manuscript_step2/source_induction"
own = [*args, "-Q", str(work), "SourceInduction"]
pristine = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
baseline = repo/"docs/direct-r-handoff/verification/step2-terminal-row-2026-11-28/certified-public-root.json"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def dump(p, data):
    p.write_text(json.dumps(data, indent=2)+"\n")
def run(stage, cmd, cwd=work):
    cmd = list(map(str, cmd))
    log = work/(stage+".log")
    print(stage, now(), flush=True)
    receipt = dict(command=cmd, cwd=str(cwd), start=now())
    with log.open("wb") as out:
        status = subprocess.run(cmd, env=env, cwd=cwd, stdout=out, stderr=subprocess.STDOUT).returncode
    receipt.update(end=now(), exit=status, log_sha256=sha(log))
    dump(work/(stage+".json"), receipt)
    if status:
        raise RuntimeError(f"{stage} exited {status}. See {log}")
    return log
def footer(log):
    return log.read_bytes().split(b"CONTEXT SUMMARY", 1)[1]
def kernel(stage, declared):
    # The same two recursively checked standard-library roots reproduce the
    # pristine context when checking new project modules individually.
    cmd = ["rocq","check","-o","-bytecode-compiler","yes",*own,
           "Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"]
    for lib in declared:
        cmd.extend(["-norec", lib])
    log = run(stage, cmd)
    s = log.read_text()
    for lib in declared:
        assert "Checking library: "+lib+"\n" in s, lib
    return log
def loaded(log):
    return {Path(s) for s in re.findall(r"^\[intern (.+?\.vo) \.\.\.", log.read_text(), re.M)}
for tool, opts in [("rocq", ["--version"]), ("ocamlc", ["-version"]), ("dune", ["--version"])]:
    run(tool+"-version", [tool,*opts])
up = work/"pristine"
up.mkdir()
run("export-pristine", ["git","archive","--format=tar","-o",work/"upstream.tar",pristine,
                        "dune-project","theories"],repo)
run("extract-pristine", ["tar","-xf",work/"upstream.tar","-C",up])
build = work/"pristine-build"
run("build-pristine", ["dune","build","--root",up,"--build-dir",build,"--cache=disabled",
                       "--display=short","--no-buffer","theories/Ranks.vo"],up)
pr = run("pristine-kernel", ["rocq","check","-silent","-o","-bytecode-compiler","yes",
          *args[:12], "-Q",build/"default/theories","PTSrk","PTSrk.Ranks"],up)
closed = {}
for name in names:
    src = work/(name+".v")
    shutil.copyfile(sources/src.name,src)
    log = run("compile-"+name, ["rocq","compile","-q",*own,src.name])
    reports = log.read_text().splitlines().count("Closed under the global context")
    assert reports > 0 and reports == src.read_text().count("Print Assumptions "), name
    closed[name] = reports
initial = ["SourceInduction."+n for n in names]
check = kernel("kernel", initial)
record = json.loads(baseline.read_text())
archive = baseline.parent/record["archive"]
assert sha(archive) == record["archive_sha256"] and record["uncovered"] == 0
with tarfile.open(archive) as tar:
    contents = tar.extractfile("inputs.json").read()
    assert hashlib.sha256(contents).hexdigest() == record["inputs_sha256"]
    old = set(json.loads(contents).values())
binder_dir = here.parent/"binder-construction"
binder = json.loads((binder_dir/"acceptance.json").read_text())
assert binder["uncovered"] == 0
with tarfile.open(binder_dir/"evidence.tar.gz") as tar:
    index = tar.extractfile("inputs.json").read()
    assert hashlib.sha256(index).hexdigest() == binder["inputs_sha256"]
    old.update(json.loads(index).values())
roots = {work/(n+".vo") for n in names}
objects = {p:sha(p) for p in loaded(check)}
assert roots <= objects.keys()
# Check each newly encountered object whose digest has no prior kernel receipt.
unseen = sorted(p for p,h in objects.items() if p not in roots and h not in old)
libraries = []
paths = [(Path(args[i+1]),args[i+2]) for i in range(0,len(args),3)]
for p in unseen:
    maps = [(len(str(d)),i,d,name) for i,(d,name) in enumerate(paths) if p.is_relative_to(d)]
    _,_,d,name = max(maps)
    libraries.append(name+"."+".".join(p.relative_to(d).with_suffix("").parts))
if unseen:
    supplement = kernel("kernel-extra",libraries)
    assert loaded(supplement) <= objects.keys() and set(unseen) <= loaded(supplement)
    assert footer(supplement) == footer(pr)
assert footer(check) == footer(pr)
dump(work/"inputs.json",{str(p):h for p,h in sorted(objects.items())})
dump(work/"acceptance.json",dict(head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=repo,text=True).strip(),
    binder_receipt_sha256=sha(binder_dir/"acceptance.json"), binder_inputs_sha256=binder["inputs_sha256"],
    base_receipt=str(baseline), base_receipt_sha256=sha(baseline), base_archive_sha256=sha(archive),
    pristine_revision=pristine, pristine_context_sha256=hashlib.sha256(b"CONTEXT SUMMARY"+footer(pr)).hexdigest(),
    scratch=str(work), source_sha256={n:sha(work/(n+".v")) for n in names}, new_objects_sha256={n:objects[work/(n+".vo")] for n in names},
    closed_reports=closed, loaded_objects=len(objects), inputs_sha256=sha(work/"inputs.json"),
    new_kernel_roots=initial, supplemental_checked=libraries,
    other_objects_matching_prior_kernel_receipt=len(objects)-len(roots)-len(unseen),uncovered=0))
print("PASS",work,closed,len(objects),"objects", len(unseen),"supplemental", flush=True)

# Keep the exact stages and dependency hashes with the candidate sources.
with tarfile.open(here/"evidence.tar.gz","w:gz") as tar:
    for path in sorted(work.iterdir()):
        if path.suffix in {".log",".json",".v"}:
            tar.add(path,arcname=path.name)
result = json.loads((work/"acceptance.json").read_text())
result["evidence_sha256"] = sha(here/"evidence.tar.gz")
result["loadpath_sha256"] = sha(here/"loadpath.json")
result["driver_sha256"] = sha(Path(__file__))
dump(here/"acceptance.json",result)
