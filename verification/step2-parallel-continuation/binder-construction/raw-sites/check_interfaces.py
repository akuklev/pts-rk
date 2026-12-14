"""Typecheck the public interfaces against the compiled original rule-12 scheduler."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
acceptance, installed_scheduler = (Path(s).resolve() for s in sys.argv[1:3])
baseline = json.loads((acceptance / "acceptance.json").read_text())
prior = set(json.loads((acceptance / "inputs.json").read_text()).values())
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
work = Path(tempfile.mkdtemp(prefix="interface-", dir=acceptance.parent))
print(work, flush=True)
scheduler = work/"scheduler"
scheduler.mkdir()
for obj in sorted(installed_scheduler.glob("*.vo")):
    shutil.copyfile(obj, scheduler/obj.name)
    src = obj.with_suffix(".v")
    if src.is_file():
        shutil.copyfile(src, scheduler/src.name)
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
paths = json.loads((here.parent / "loadpath.json").read_text())
paths = [s.replace("/Users/akuklev/air/pts-rk", str(repo)).replace(
    "/Users/akuklev/.local/share/pts-rk-ci/opam/pts-rk-ci", str(prefix)) for s in paths]
paths += ["-Q", str(acceptance), "BinderConstruction", "-Q", str(work), "BinderInterface",
          "-Q", str(scheduler), "SourceInduction"]

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p, obj):
    p.write_text(json.dumps(obj, indent=2)+"\n")
def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def run(stage, cmd):
    log = work/(stage+".log")
    receipt = dict(command=cmd, cwd=str(work), start=stamp())
    with log.open("wb") as out:
        r = subprocess.run(cmd, cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT)
    receipt.update(end=stamp(), exit=r.returncode, log_sha256=sha(log))
    save(work/(stage+".json"), receipt)
    print(stage, r.returncode, flush=True)
    r.check_returncode()
    return log
def loaded(log):
    return {Path(s) for s in re.findall(r"^\[intern (.+?\.vo) \.\.\.", log.read_text(), re.M)}
def check(stage, modules):
    cmd = ["rocq", "check", "-o", "-bytecode-compiler", "yes", *paths,
           "Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder"]
    for m in modules:
        cmd += ["-norec", m]
    log = run(stage, cmd)
    contents = log.read_bytes()
    for m in modules:
        assert f"Checking library: {m}\n".encode() in contents, m
    context = b"CONTEXT SUMMARY" + contents.split(b"CONTEXT SUMMARY", 1)[1]
    assert hashlib.sha256(context).hexdigest() == baseline["pristine_context_sha256"]
    return log

shutil.copyfile(here/"Interface.v", work/"Interface.v")
log = run("interface-compile", ["rocq", "compile", "-q", *paths, "Interface.v"])
assert log.read_text().splitlines().count("Closed under the global context") == 2
lib = "BinderInterface.Interface"
probe = check("interface-kernel", [lib])
objects = {p: sha(p) for p in loaded(probe)}
extra = sorted(p for p,h in objects.items() if h not in prior and p != work/"Interface.vo")
mappings = [(Path(paths[i+1]), paths[i+2]) for i in range(0, len(paths), 3)]
names = []
for p in extra:
    options = [(len(str(d)), index, d, lib) for index, (d,lib) in enumerate(mappings) if p.is_relative_to(d)]
    _,_,root,library = max(options)
    names.append(library+"."+".".join(p.relative_to(root).with_suffix("").parts))
full = check("scheduler-kernel", names)
assert loaded(full) <= objects.keys()
save(work/"interface-inputs.json", {str(p):h for p,h in sorted(objects.items())})
save(work/"join.json",dict(work=str(work), proof_acceptance_sha256=sha(acceptance/"acceptance.json"),
     scheduler=str(installed_scheduler), scheduler_snapshot=str(scheduler), interface_sha256=sha(here/"Interface.v"), adapter_sha256=sha(here/"check_interfaces.py"),
     objects=len(objects), matched_prior=len(objects)-1-len(extra), checked=[lib,*names],
     inputs_sha256=sha(work/"interface-inputs.json"), closed=2, uncovered=0,
     pristine_context_sha256=baseline["pristine_context_sha256"],
     scheduler_sources={p.stem:sha(scheduler/(p.stem+".v")) for p in extra if p.parent==scheduler}))
print("PASS",len(objects),"objects",len(names),"additional checks",flush=True)
