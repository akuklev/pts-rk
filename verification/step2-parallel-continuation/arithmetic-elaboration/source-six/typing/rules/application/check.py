"""Check the new consumer against the exact completed comparison acceptance."""
from datetime import datetime, timezone
from hashlib import sha256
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
parent = package.parent
anchor = json.loads((parent / "receipt.json").read_bytes())
accepted = Path(sys.argv[1] if len(sys.argv) > 1 else anchor["work"]).resolve()
work = Path(tempfile.mkdtemp(prefix="application-bridge-", dir=accepted.parent))
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
unit = "ManuscriptSourceWrites.ApplicationBridge"
source = repo/"theories/self_consistency/manuscript_step2/arithmetic_elaboration/source_six/typing/writes/ApplicationBridge.v"
def digest(data):
    return sha256(data).hexdigest()
def sha(path):
    return digest(path.read_bytes())
def save(path, d):
    path.write_text(json.dumps(d, indent=2) + "\n")
def run(name, args):
    log = work/(name + ".log")
    start = datetime.now(timezone.utc).isoformat()
    with log.open("wb") as out:
        r = subprocess.run(args,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT)
    end = datetime.now(timezone.utc).isoformat()
    save(work/(name+".json"),dict(argv=args,cwd=str(work),start=start,end=end,exit=r.returncode,sha256=sha(log)))
    if r.returncode:
        raise RuntimeError(log.read_text()[-2000:])
    return log
assert sha(parent/"evidence.tar.gz") == anchor["evidence_sha256"] and anchor["uncovered"] == 0
with tarfile.open(parent/"evidence.tar.gz") as tar:
    inventory = tar.extractfile("inputs.json").read()
    assert digest(inventory) == anchor["inputs_sha256"]
    prior = set(json.loads(inventory).values())
    path_data = tar.extractfile("loadpath.json").read()
    assert path_data == (accepted/"loadpath.json").read_bytes()
    pristine = tar.extractfile("pristine.log").read().split(b"CONTEXT SUMMARY",1)[1]
flags = [*json.loads(path_data),"-Q",str(work),"ManuscriptSourceWrites"]
shutil.copyfile(source,work/source.name)
run("version",["rocq","--version"])
compiled = run("compile",["rocq","compile","-q",*flags,str(work/source.name)])
assert compiled.read_text().splitlines().count("Closed under the global context") == 2
out = run("kernel",["rocq","check","-o","-bytecode-compiler","yes",*flags,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder","-norec",unit])
log = out.read_bytes()
assert b"Modules were successfully checked" in log and log.count(b"CONTEXT SUMMARY")==1
assert log.split(b"CONTEXT SUMMARY",1)[1]==pristine
assert digest(b"CONTEXT SUMMARY"+pristine)==anchor["pristine_footer_sha256"]
entries = re.findall(r"^\[intern (.+?\.vo) \.\.\.",log.decode(),re.M)
assert len(entries)==len(set(entries))
loaded = {p:sha(Path(p)) for p in entries}
obj = str(work/"ApplicationBridge.vo")
assert obj in loaded and set(loaded.values())-{loaded[obj]} <= prior
checked = re.findall(r"^Checking library: (\S+)",log.decode(),re.M)
assert unit in checked and len(loaded)==1+sum(d in prior for d in loaded.values())
save(work/"inputs.json",loaded)
with tarfile.open(package/"evidence.tar.gz","w:gz") as tar:
    for p in work.iterdir():
        if p.suffix in (".log",".json",".v"):
            tar.add(p,arcname=p.name)
    tar.add(__file__,arcname="check.py")
    tar.add(source.with_name("dune"),arcname="dune")
save(package/"receipt.json",dict(unit=unit,work=str(work),parent_receipt_sha256=sha(parent/"receipt.json"),
     source_sha256=sha(source),object_sha256=loaded[obj],closed=["from_scopes","at_formation"],loaded=len(loaded),
     prior_matching=len(loaded)-1,checked=len(checked),uncovered=0,pristine_footer_sha256=anchor["pristine_footer_sha256"],
     archive_sha256=sha(package/"evidence.tar.gz")))
print("PASS",unit,len(loaded),"loaded",flush=True)
