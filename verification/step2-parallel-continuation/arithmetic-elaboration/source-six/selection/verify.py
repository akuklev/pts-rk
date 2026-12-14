"""Check the selection roots and match every imported object to a recursive receipt."""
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

package = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
work = Path(tempfile.mkdtemp(prefix="source-six-selection-", dir=sys.argv[1])).resolve()
print(work, flush=True)
prefix = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path, value):
    path.write_text(json.dumps(value, indent=2)+"\n")
def run(name, cmd):
    log = work/(name+".log")
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with log.open("wb") as stream:
        exit_code = subprocess.run(cmd, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT).returncode
    save(work/(name+".json"), dict(argv=list(map(str,cmd)),cwd=str(work),exit=exit_code,
         start=started,end=datetime.datetime.now(datetime.timezone.utc).isoformat(),sha256=sha(log)))
    if exit_code:
        raise RuntimeError(log.read_text()[-1800:])
    return log
def footer(log):
    raw = log.read_bytes()
    assert raw.count(b"CONTEXT SUMMARY")==1 and b"Modules were successfully checked" in raw
    return raw[raw.index(b"CONTEXT SUMMARY"):]
previous, anchors = {}, {}
for p in (package.parent, package.parent/"occurrences"):
    receipt = json.loads((p/"receipt.json").read_bytes())
    bundle = p/"evidence.tar.gz"
    assert sha(bundle)==receipt["evidence_sha256"]
    with tarfile.open(bundle) as evidence:
        data = evidence.extractfile("inputs.json").read()
        assert hashlib.sha256(data).hexdigest()==receipt["inputs_sha256"]
        previous.update(json.loads(data))
    anchors[str(p.relative_to(repo))]=sha(p/"receipt.json")
old = Path(json.loads((package.parent/"occurrences/receipt.json").read_bytes())["work"])
flags = json.loads((package.parent/"occurrences/loadpath.json").read_bytes())+["-Q",str(old/"ours"),"ManuscriptSourceSix","-Q",str(work),"ManuscriptSourceSix"]
names = json.loads((package/"roots.json").read_bytes())
source_dir = repo/"theories/self_consistency/manuscript_step2/arithmetic_elaboration/source_six"
sources, reports = {}, {}
run("version",["rocq","--version"])
for name in names:
    source = work/(name+".v")
    shutil.copyfile(source_dir/source.name,source)
    sources[name]=sha(source)
    log=run("compile-"+name,["rocq","compile","-q",*flags,source])
    reports[name]=log.read_text().splitlines().count("Closed under the global context")
    assert reports[name]==source.read_text().count("Print Assumptions ")>0
probes = [n+"."+s for n,ss in names.items() for s in ss]
probe=work/"Probe.v"
probe.write_text("From ManuscriptSourceSix Require "+" ".join(names)+".\n"+
                 "".join(f"Check {n}.\nPrint Assumptions {n}.\n" for n in probes))
log=run("probe",["rocq","repl","-batch","-q",*flags,"-l",probe])
assert log.read_text().splitlines().count("Closed under the global context")==len(probes)
roots=["ManuscriptSourceSix."+n for n in names]
checker=["rocq","check","-o","-bytecode-compiler","yes"]
base=old/"pristine-build/default/theories"
ref=run("pristine",[*checker,"-Q",base,"PTSrk","PTSrk.Ranks"])
log=run("kernel",[*checker,*flags,"-norec",*roots])
result=log.read_text()
direct=set(re.findall(r"^Checking library: (\S+)",result,re.M))
loaded={p:sha(Path(p)) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",result,re.M)}
assert set(roots)<=direct
owned={str(work/(n+".vo")) for n in names}
assert owned<=set(loaded)
uncovered={p:d for p,d in loaded.items() if p not in owned and previous.get(p)!=d}
save(work/"uncovered.json",uncovered)
if uncovered:
    log=run("recursive",[*checker,*flags,*roots])
    result=log.read_text()
    direct=set(re.findall(r"^Checking library: (\S+)",result,re.M))
    loaded={p:sha(Path(p)) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",result,re.M)}
    assert len(direct)==len(loaded) and set(roots)<=direct
assert footer(log)==footer(ref)==(repo/"_build/nov30-typed-terminal-accept/pristine-footer.txt").read_bytes()
save(work/"inputs.json",loaded)
save(work/"checked.json",sorted(direct))
archive=package/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as out:
    for path in sorted(work.iterdir()):
        if path.suffix in {".v",".log",".json"}:
            out.add(path,arcname=path.name)
    for path in (package/"verify.py",package/"roots.json"):
        out.add(path,arcname="driver/"+path.name)
save(package/"receipt.json",dict(work=str(work),platform=sys.platform,sources=sources,reports=reports,
     probes=probes,loaded=len(loaded),directly_checked=len(direct),recursive_fallback=bool(uncovered),
     prior_recursively_checked=sum(1 for p,d in loaded.items() if p not in owned and previous.get(p)==d),
     prior_receipts=anchors,pristine_footer_sha256=hashlib.sha256(footer(ref)).hexdigest(),
     pristine_checked=len(re.findall(r"^Checking library:",ref.read_text(),re.M)),inputs_sha256=sha(work/"inputs.json"),
     driver_sha256=sha(package/"verify.py"),evidence_sha256=sha(archive)))
print("PASS",len(direct),len(loaded),flush=True)
