"""Compile the physical writers and the cap join in one coherent Rocq library universe."""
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
src = repo/"theories/self_consistency/manuscript_step2"
port = package.parent.parent/"registered/port"
ref = json.loads((port/"receipt.json").read_bytes())
prefix = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"),ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
work = Path(tempfile.mkdtemp(prefix="typing-cap-join-",dir=sys.argv[1])).resolve()
print(work,flush=True)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(p,v):
    p.write_text(json.dumps(v,indent=2)+"\n")
def run(name,argv):
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    argv = list(map(str,argv))
    log=work/(name+".log")
    with log.open("wb") as stream:
        rc=subprocess.run(argv,cwd=work,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
    save(log.with_suffix(".json"),dict(argv=argv,cwd=str(work),start=start,end=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        exit=rc,sha256=sha(log)))
    if rc:
        raise RuntimeError(log.read_text()[-1600:])
    return log
def footer(log):
    data=log.read_bytes()
    assert data.count(b"CONTEXT SUMMARY")==1 and b"Modules were successfully checked" in data
    return data[data.index(b"CONTEXT SUMMARY"):]
groups = {
  "ManuscriptPassCertificateCost":("arithmetic_pass/preservation/cost",["Physical","Pricing","Writes"]),
  "ManuscriptSourceTyping":("arithmetic_elaboration/source_six/typing",["PhysicalWrites","FormationSites","Faithful"]),
  "ManuscriptSourceSix":("arithmetic_elaboration/source_six",["FormationJoin","SortClassifier"]),
  "SourceFormationProbe":("",["Probe"]),
}
assert sha(port/"loadpath.json")==ref["loadpath_sha256"]
flags=json.loads((port/"loadpath.json").read_bytes())+["-Q",str(Path(ref["work"])/"ours"),"ManuscriptSourceSix"]
for ns in groups:
    dest=work/ns
    dest.mkdir()
    flags.extend(["-Q",str(dest),ns])
units={}
reports={}
sources={}
for ns,(folder,names) in groups.items():
    for name in names:
        source=src/folder/(name+".v") if ns!="SourceFormationProbe" else package/"Probe.v"
        p=work/ns/source.name
        shutil.copyfile(source,p)
        assert sha(p)==sha(source)
        unit=ns+"."+name
        sources[unit]=sha(p)
        log=run(name,["rocq","compile","-q",*flags,p])
        reports[unit]=log.read_text().splitlines().count("Closed under the global context")
        assert reports[unit]==p.read_text().count("Print Assumptions ")
        units[unit]=p.with_suffix(".vo")
probe=work/"declarations.v"
probe.write_text("Require SourceFormationProbe.Probe.\nCheck SourceFormationProbe.Probe.actual.\nPrint Assumptions SourceFormationProbe.Probe.actual.\n")
pl=run("declarations",["rocq","repl","-batch","-q",*flags,"-l",probe])
assert pl.read_text().splitlines().count("Closed under the global context")==1
check=["rocq","check","-o","-bytecode-compiler","yes"]
reference=run("pristine",[*check,"-Q",Path(ref["work"])/"pristine-build/default/theories","PTSrk","PTSrk.Ranks"])
assert hashlib.sha256(footer(reference)).hexdigest()==ref["pristine_footer_sha256"]
cmd=[*check,*flags,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"]
for unit in units:
    cmd+=["-norec",unit]
log=run("kernel",cmd)
assert footer(log)==footer(reference)
assert sha(port/"evidence.tar.gz")==ref["evidence_sha256"]
with tarfile.open(port/"evidence.tar.gz") as f:
    previous=f.extractfile("inputs.json").read()
assert hashlib.sha256(previous).hexdigest()==ref["inputs_sha256"]
known=set(json.loads(previous).values())
def coverage(log):
    text=log.read_text()
    return set(re.findall(r"^Checking library: (\S+)",text,re.M)),{p:sha(Path(p)) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",text,re.M)}
checked,loaded=coverage(log)
assert set(units)<=checked
missing=[p for p,d in loaded.items() if d not in known and Path(p) not in units.values()]
if missing:
    # Some .vo files in the checked dependency closure were first used by the writers.
    # Logical names and paths are recorded in the actual Rocq import actions.
    table=json.loads((port/"loadpath.json").read_bytes())
    mappings=sorted(((Path(table[i+1]),table[i+2]) for i in range(0,len(table),3)),key=lambda item:-len(item[0].parts))
    for p in missing:
        path=Path(p)
        root,ns=next((d,n) for d,n in mappings if path.is_relative_to(d))
        name=".".join([ns,*path.relative_to(root).with_suffix("").parts])
        cmd+=["-norec",name]
    log=run("supplement",cmd)
    assert footer(log)==footer(reference)
    checked,loaded=coverage(log)
    assert len(missing)==len(set(missing))
    assert all(name in checked for flag,name in zip(cmd,cmd[1:]) if flag=="-norec")
save(work/"inputs.json",loaded)
save(work/"extra.json",missing)
save(work/"checked.json",sorted(checked))
archive=package/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as f:
    for p in sorted(work.rglob("*")):
        if p.is_file() and p.suffix in {".log",".json",".v"}:f.add(p,arcname=str(p.relative_to(work)))
    f.add(Path(__file__),arcname="driver.py")
save(package/"receipt.json",dict(work=str(work),sources=sources,reports=reports,loaded=len(loaded),kernel_checked=len(checked),
  inputs_sha256=sha(work/"inputs.json"),driver_sha256=sha(Path(__file__)),pristine_footer_sha256=ref["pristine_footer_sha256"],
  prior_receipt_sha256=sha(port/"receipt.json"),evidence_sha256=sha(archive)))
print("PASS",len(checked),len(loaded),flush=True)
