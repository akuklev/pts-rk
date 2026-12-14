"""Rebuild rule 13, check the consumer type, and account for its loaded objects."""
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
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
base, previous_join, scheduler, parent = (Path(p).resolve() for p in sys.argv[1:])
work = Path(tempfile.mkdtemp(prefix="accept-", dir=parent))
print(work, flush=True)
local = work / "binder"
local.mkdir()
src = repo / "theories/self_consistency/manuscript_step2/binder_construction/lambda_equality"
switch = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch/"lib"),
           ROCQLIB=str(switch/"lib/coq"), ROCQRUNTIMELIB=str(switch/"lib/rocq-runtime"))
paths = [s.replace("/Users/akuklev/air/pts-rk", str(repo)).replace(
    "/Users/akuklev/.local/share/pts-rk-ci/opam/pts-rk-ci", str(switch))
         for s in json.loads((here.parent/"loadpath.json").read_text())]
paths += ["-Q", str(base), "BinderConstruction", "-Q", str(scheduler), "SourceInduction", "-Q", str(local), "BinderLambda"]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def save(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def run(name, cmd):
    log = work/(name + ".log")
    report = dict(command=cmd, cwd=str(local), start=stamp())
    with log.open("wb") as out:
        status = subprocess.run(cmd, cwd=local, env=env, stdout=out, stderr=subprocess.STDOUT)
    report.update(end=stamp(), exit=status.returncode, log_sha256=sha(log))
    save(work/(name+".json"), report)
    print(name, status.returncode, flush=True)
    status.check_returncode()
    return log

def footer(log):
    return b"CONTEXT SUMMARY" + log.read_bytes().split(b"CONTEXT SUMMARY", 1)[1]

def loaded(log):
    return {Path(s) for s in re.findall(r"^\[intern (.+?\.vo) \.\.\.", log.read_text(), re.M)}

def check(name, modules):
    cmd = ["rocq", "check", "-o", "-bytecode-compiler", "yes", *paths, "Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder"]
    for mod in modules:
        cmd.extend(["-norec", mod])
    log = run(name, cmd)
    for mod in modules:
        assert "Checking library: "+mod+"\n" in log.read_text()
    assert footer(log) == footer(pristine)
    return loaded(log)

prior = json.loads((previous_join/"join.json").read_text())
assert sha(previous_join/"interface-inputs.json") == prior["inputs_sha256"]
assert sha(base/"acceptance.json") == prior["proof_acceptance_sha256"]
hashes = set(json.loads((previous_join/"interface-inputs.json").read_text()).values())
modules = ["LambdaClauses", "LambdaChildren", "LambdaRank", "LambdaPacket", "SchedulerInterface"]
for name in modules:
    original = (here if name == "SchedulerInterface" else src) / (name+".v")
    shutil.copyfile(original, local/original.name)
reports = {}
for name in modules:
    log = run(name, ["rocq", "compile", "-q", *paths, name+".v"])
    reports[name] = log.read_text().splitlines().count("Closed under the global context")
assert list(reports.values()) == [1, 1, 1, 2, 1]
pristine = run("pristine", ["rocq","check","-silent","-o","-bytecode-compiler","yes",
    *paths[:12], "-Q",str(base/"pristine-build/default/theories"),"PTSrk","PTSrk.Ranks"])
assert hashlib.sha256(footer(pristine)).hexdigest() == prior["pristine_context_sha256"]
roots = ["BinderLambda."+name for name in modules]
objects = {p:sha(p) for p in check("kernel", roots)}
extra = sorted(p for p,h in objects.items() if h not in hashes and p.parent != local)
maps = [(Path(paths[i+1]), paths[i+2]) for i in range(0,len(paths),3)]
extra_names = []
for p in extra:
    _,_,root,lib = max((len(str(d)),i,d,lib) for i,(d,lib) in enumerate(maps) if p.is_relative_to(d))
    extra_names.append(lib+"."+".".join(p.relative_to(root).with_suffix("").parts))
if extra_names:
    assert check("supplement", extra_names) <= objects.keys()
fresh = {local/(name+".vo") for name in modules} | set(extra)
assert fresh <= objects.keys() and all(h in hashes for p,h in objects.items() if p not in fresh)
save(work/"inputs.json", {str(p):h for p,h in sorted(objects.items())})
save(work/"receipt.json", dict(work=str(work), head=subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip(),
    prior_join=sha(previous_join/"join.json"), pristine_context_sha256=prior["pristine_context_sha256"],
    source_sha256={p.name:sha(p) for p in sorted(local.glob("*.v"))},
    checked_object_sha256={str(p):objects[p] for p in sorted(fresh)}, closed=reports,
    scheduler_sources={p.stem:sha(p.with_suffix(".v")) for p in objects if p.parent==scheduler},
    loaded=len(objects), matched_prior=len(objects)-len(fresh), kernel_roots=roots, supplement=extra_names,
    uncovered=0, inputs_sha256=sha(work/"inputs.json")))
print("PASS",len(objects),"loaded objects",len(fresh),"checked",flush=True)
