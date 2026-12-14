"""Check the bounded bottom-query corollary against the exact recursive source-cap audit."""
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
repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
def digest(data):
    return hashlib.sha256(data).hexdigest()
def file_hash(path):
    return digest(path.read_bytes())
def save(path, data):
    path.write_text(json.dumps(data,indent=2)+"\n")
def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
previous = json.loads((package/"receipt.json").read_bytes())
assert previous["evidence_sha256"]==file_hash(package/"evidence.tar.gz")
with tarfile.open(package/"evidence.tar.gz") as archive:
    read = lambda path:archive.extractfile(path).read()
    inventory = read("inputs.json")
    assert digest(inventory)==previous["inputs_sha256"]
    pinned = json.loads(inventory)
    options = json.loads(read("compile-SourceCapRoot.json"))["argv"][3:-1]
    pristine = read("pristine.log").split(b"CONTEXT SUMMARY",1)[1]
work = Path(tempfile.mkdtemp(prefix="closed-cap-",dir=sys.argv[1])).resolve()
print(work,flush=True)
options += ["-Q",str(work),"ManuscriptArithmeticElaboration"]
switch = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ,PATH=f"{switch}/bin:{os.environ['PATH']}",OCAMLPATH=str(switch/"lib"),
           ROCQLIB=str(switch/"lib/coq"),ROCQRUNTIMELIB=str(switch/"lib/rocq-runtime"))
def run(name,cmd):
    start = utc()
    log = work/(name+".log")
    with log.open("wb") as out:
        code = subprocess.run(cmd,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT).returncode
    save(work/(name+".json"),dict(argv=cmd,start=start,end=utc(),cwd=str(work),exit=code,sha256=file_hash(log)))
    if code:
        raise RuntimeError(log.read_text()[-1400:])
    return log.read_text()
src = work/"SourceCapClosed.v"
shutil.copyfile(repo/"theories/self_consistency/manuscript_step2/arithmetic_elaboration"/src.name,src)
assert run("compile",["rocq","compile","-q",*options,src.name]).splitlines().count("Closed under the global context")==3
probe = work/"Probe.v"
probe.write_text("From ManuscriptArithmeticElaboration Require SourceCapClosed.\n"+"".join(
    f"Check SourceCapClosed.{name}.\nPrint Assumptions SourceCapClosed.{name}.\n" for name in ["from_query","matrix","closed"]))
assert run("probe",["rocq","repl","-batch","-q",*options,"-l",probe.name]).splitlines().count("Closed under the global context")==3
unit = "ManuscriptArithmeticElaboration.SourceCapClosed"
out = run("kernel",["rocq","check","-o","-bytecode-compiler","yes",*options,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder","-norec",unit])
assert "Modules were successfully checked" in out and ("Checking library: "+unit+"\n") in out
assert out.split("CONTEXT SUMMARY",1)[1].encode()==pristine
objects = {Path(p):file_hash(Path(p)) for p in set(re.findall(r"^\[intern (.+?\.vo) \.\.\.",out,re.M))}
root = src.with_suffix(".vo")
assert root in objects
for p,h in objects.items():
    assert p==root or pinned.get(str(p))==h,(p,h)
save(work/"inputs.json",{str(p):h for p,h in sorted(objects.items())})
evidence = package/"closed-evidence.tar.gz"
with tarfile.open(evidence,"w:gz") as archive:
    for p in sorted(work.iterdir()):
        if p.suffix in {".v",".json",".log"}:archive.add(p,arcname=p.name)
save(package/"closed-receipt.json",dict(work=str(work),source_sha256=file_hash(src),root=unit,compile_reports=3,
    probe_reports=3,loaded=len(objects),matching_recursive_audit=len(objects)-1,uncovered=0,
    directly_checked=sorted(re.findall(r"^Checking library: (\S+)",out,re.M)),prior_sha256=file_hash(package/"receipt.json"),
    pristine_footer_sha256=previous["pristine_footer_sha256"],inputs_sha256=file_hash(work/"inputs.json"),
    driver_sha256=file_hash(Path(__file__)),evidence_sha256=file_hash(evidence)))
print("PASS",len(objects),"covered",flush=True)
