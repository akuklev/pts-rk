"""Fresh targeted verification against the immutable zero-margin evidence."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tarfile
from tempfile import mkdtemp

repo = Path.cwd()
src = Path(__file__).resolve().parent
scratch = repo / "_build/proof-specific-dec3"
scratch.mkdir(exist_ok=True)
work = Path(mkdtemp(prefix="audit-", dir=scratch))
previous = src.parent / "step3-finite-selection/zero-margin"
baseline = work / "upstream"
baseline.mkdir()
spec = importlib.util.spec_from_file_location("baseline", src.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.pristine(repo, baseline)
rocq, *flags = json.loads((repo / "_build/finite-selection-dec3/zero-fresh/flags.json").read_text())
flags.extend(["-Q", str(work), "ProofSpecific"])
env = dict(os.environ, OCAMLPATH=str(Path(rocq).parents[1] / "lib"))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(phase, cmd):
    log = work / (phase + ".log")
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with log.open("wb") as stream:
        r = subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT, env=env, timeout=180)
    (work / (phase + ".json")).write_text(json.dumps(dict(argv=cmd, start=start,
        end=datetime.datetime.now(datetime.timezone.utc).isoformat(), exit=r.returncode, log=sha(log))))
    if r.returncode: raise RuntimeError(log)
    return log
print(work, flush=True)
if sha(previous/"evidence.tar.gz") != json.loads((previous/"receipt.json").read_text())["evidence"]["sha256"]:
    sys.exit("predecessor archive mismatch")
with tarfile.open(previous / "evidence.tar.gz") as t:
    accepted = {v["object"] for v in json.load(t.extractfile("candidate/coverage.json")).values()}
pristine = json.loads((baseline / "pristine.json").read_text())
accepted.update(pristine["objects"].values())
units = {"Target":2, "Fields":4, "Search":2, "Direct":1}
for name, reports in units.items():
    p = work / (name + ".v")
    shutil.copyfile(src/p.name,p)
    assert run(name,[rocq,"compile","-q",*flags,str(p)]).read_text().count("Closed under the global context")==reports
roots = {"ProofSpecific."+name for name in units}
roots.update(["Corelib.ssr.ssrunder","Stdlib.Arith.PeanoNat"])
maps = [(Path(flags[i+1]), flags[i+2]) for i in range(len(flags)) if flags[i]=="-Q"]
def name(path):
    for directory,prefix in maps:
        if path.is_relative_to(directory): return prefix+"."+ ".".join(path.relative_to(directory).with_suffix("").parts)
    if "/theories/" in str(path):
        return "Corelib."+str(path).split("/theories/")[-1][:-3].replace("/",".")
    if "/user-contrib/" in str(path):
        return str(path).split("/user-contrib/")[-1][:-3].replace("/",".")
    raise ValueError(path)
for attempt in range(3):
    log = run("kernel"+str(attempt),[rocq,"check","-bytecode-compiler","yes","-o",*flags,
           *(arg for unit in sorted(roots) for arg in ("-norec",unit))])
    data=log.read_bytes()
    checked=set(k.decode() for k in re.findall(rb"^Checking library: ([\w.']+)\s*$",data,re.M))
    paths=[Path(os.fsdecode(p)) for p in re.findall(rb"^\[intern (.+?\.vo) \.\.\.",data,re.M)]
    coverage={name(p):{"object":sha(p),"path":str(p)} for p in paths}
    assert len(coverage)==len(paths) and len(paths)>4500
    missing={k for k,v in coverage.items() if k not in checked and v["object"] not in accepted}
    if not missing: break
    roots.update(missing)
else: raise RuntimeError(missing)
assert data[data.index(b"CONTEXT SUMMARY"):] == (baseline/"pristine-context.txt").read_bytes()
assert roots<=checked
for k,row in coverage.items(): row["verification"]="direct" if k in checked else "inherited-sha256"
(work/"coverage.json").write_text(json.dumps(coverage,sort_keys=True))
summary=dict(pristine=pristine["libraries"],loaded=len(coverage),direct=len(checked),inherited=len(coverage)-len(checked),
             uncovered=0,closed=sum(units.values()),kernel=sha(log),context=pristine["context_sha256"])
(work/"summary.json").write_text(json.dumps(summary,indent=2))
print(summary,flush=True)
