"""Recompile a source supplement against a sealed predecessor, then recursively kernel check it."""
import argparse
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[4]
SOURCES = PROJECT / "theories/self_consistency/hw_transfer"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def verify(p, digest):
    if sha(p) != digest:
        raise ValueError(f"Hash mismatch: {p}")


def dump(p, data):
    p.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def utc():
    return datetime.now(timezone.utc).isoformat()


def pack(path, items):
    hashes = {k:sha(p) for k,p in items.items()}
    manifest = json.dumps(hashes, indent=2, sort_keys=True).encode()+b"\n"
    with tarfile.open(path,"x:gz") as t:
        for k,p in sorted(items.items()):
            t.add(p, arcname=k, recursive=False)
        row=tarfile.TarInfo("manifest.json")
        row.size=len(manifest)
        t.addfile(row, io.BytesIO(manifest))
    with tarfile.open(path) as t:
        if sorted(t.getnames()) != sorted([*items,"manifest.json"]) or t.extractfile("manifest.json").read()!=manifest:
            raise ValueError(f"Incomplete archive: {path}")
        for k,h in hashes.items():
            if hashlib.sha256(t.extractfile(k).read()).hexdigest()!=h:
                raise ValueError(k)
    return dict(name=path.name,members=len(items)+1,sha256=sha(path),all_members_read_back=True)


parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("base",type=Path,help="sealed predecessor evidence directory")
parser.add_argument("pin",help="SHA-256 of its receipt")
parser.add_argument("freeze",type=Path)
parser.add_argument("out",type=Path,help="fresh work directory")
parser.add_argument("dest",type=Path,help="supplement receipt directory")
parser.add_argument("probes",type=Path,nargs="+")
a=parser.parse_args()
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
dest=a.dest.resolve()
dest.mkdir(parents=True,exist_ok=True)
if any((dest/k).exists() for k in ("receipt.json","sources.tar.gz","evidence.tar.gz")):
    raise FileExistsError(dest)
base=a.base.resolve()
verify(base/"receipt.json",a.pin)
prior=json.loads((base/"receipt.json").read_bytes())
for kind in ("sources","evidence"):
    verify(base/prior[kind]["name"],prior[kind]["sha256"])
with tarfile.open(base/prior["evidence"]["name"]) as t:
    predecessor=json.load(t.extractfile("candidate/closure.json"))
    cmds=json.load(t.extractfile("candidate/stages.json"))
    footer=t.extractfile("candidate/context.txt").read()
if hashlib.sha256(footer).hexdigest()!=prior["identical_context_sha256"]:
    raise ValueError("Invalid pristine baseline")
for p,h in predecessor.items():
    verify(Path(p),h)
shutil.copyfile(a.freeze,out/"freeze.json")
freeze=json.loads((out/"freeze.json").read_bytes())
pins=freeze["units"]
for p,h in freeze.get("registrations",{}).items():
    verify(PROJECT/p,h)
orig={k:SOURCES/(k.replace(".","/")+".v") for k in pins}
for k,p in orig.items():
    verify(p,pins[k])
for p in a.probes:
    key="SupplementAudit."+p.stem
    if key in orig:
        raise ValueError(key)
    orig[key]=p.resolve()
src={}
for k,p in orig.items():
    q=out/(k.replace(".","/")+".v")
    q.parent.mkdir(exist_ok=True)
    shutil.copyfile(p,q)
    src[q]=k

argv=cmds[-1]["argv"]
rocq=Path(argv[0])
flags=[v for i,tok in enumerate(argv) if tok=="-Q" for v in argv[i:i+3]]
for lib in sorted({k.split(".")[0] for k in orig}):
    flags.extend(["-Q",str(out/lib),lib])
env=dict(os.environ,PATH=str(rocq.parent)+":"+os.environ["PATH"],OCAMLPATH=str(rocq.parent.parent/"lib"))
stages=[]


def run(stage,args):
    cmd=list(map(str,[rocq,*args]))
    log=out/(stage+".log")
    start=utc()
    with log.open("wb") as stream:
        r=subprocess.run(cmd,cwd=out,env=env,stdout=stream,stderr=subprocess.STDOUT)
    stages.append(dict(stage=stage,argv=cmd,start=start,end=utc(),exit=r.returncode,log_sha256=sha(log)))
    dump(out/"stages.json",stages)
    if r.returncode:
        raise SystemExit(f"{stage} exited {r.returncode}\n{log.read_text()[-1500:]}")
    return log


order=run("order",["dep","-sort",*flags,*src])
seq=[Path(x) for x in order.read_text().split() if x.endswith(".v") and Path(x) in src]
if len(seq)!=len(src) or set(seq)!=set(src):
    raise ValueError("Missing or repeated source in sort")
reports={}
for p in seq:
    key=src[p]
    log=run(key,["compile","-q",*flags,p])
    reported=log.read_text().splitlines().count("Closed under the global context")
    wanted=len(re.findall(r"^\s*Print Assumptions\s",p.read_text(),re.M))
    if wanted!=reported or (key.startswith("SupplementAudit.") and not wanted):
        raise ValueError(f"{key}: {reported} closed vs {wanted} requested")
    reports[key]=reported
kernel=run("kernel",["check","-bytecode-compiler","yes","-o",*flags,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder",*orig])
raw=kernel.read_bytes()
checked=set(re.findall(r"^Checking library: ([\w.']+)\s*$",raw.decode(),re.M))
loaded={Path(os.fsdecode(p)).resolve() for p in re.findall(rb"^\[intern (.+?\.vo) \.\.\.",raw,re.M)}
if len(checked)!=len(loaded) or set(orig)-checked or {p.with_suffix(".vo") for p in seq}-loaded:
    raise ValueError("Incomplete coverage")
if raw.count(b"CONTEXT SUMMARY")!=1 or raw.count(b"Modules were successfully checked")!=1 or not raw.endswith(footer):
    raise ValueError("Kernel inventory differs from pristine")
(out/"context.txt").write_bytes(footer)
closure={str(p):sha(p) for p in loaded}
dump(out/"closure.json",closure)
prior_hashes=set(predecessor.values())
inherited=sum(d in prior_hashes for d in closure.values())
result=dict(units=len(pins),probe_units=len(a.probes),reports=reports,closed_reports=sum(reports.values()),
            directly_checked=len(checked),exact_prior_matches=inherited,uncovered=0,
            pristine_libraries=prior["pristine_libraries"],identical_context_sha256=prior["identical_context_sha256"],
            kernel_start=stages[-1]["start"],kernel_end=stages[-1]["end"],kernel_sha256=sha(kernel),
            predecessor_sha256=a.pin,freeze_sha256=sha(out/"freeze.json"))
sourcefiles={str(Path(__file__).resolve().relative_to(PROJECT)):Path(__file__).resolve()}
objects={}
for p,key in src.items():
    verify(orig[key],sha(p))
    if key in pins:
        verify(p,pins[key])
    sourcefiles[str(orig[key].relative_to(PROJECT))]=p
    objects[key]=sha(p.with_suffix(".vo"))
for p,h in freeze.get("registrations",{}).items():
    verify(PROJECT/p,h)
    sourcefiles[p]=PROJECT/p
dump(out/"objects.json",objects)
dump(out/"result.json",result)
for s in stages:
    verify(out/(s["stage"]+".log"),s["log_sha256"])
evidence={"candidate/"+p.name:p for p in out.iterdir() if p.is_file() and p.suffix in (".log",".json",".txt")}
evidence["predecessor/receipt.json"]=base/"receipt.json"
result.update(sources=pack(dest/"sources.tar.gz",sourcefiles),evidence=pack(dest/"evidence.tar.gz",evidence),
              sealed_utc=utc(),status="accepted")
dump(dest/"receipt.json",result)
if json.loads((dest/"receipt.json").read_text())!=result:
    raise ValueError("Receipt readback")
print(f"{len(pins)} units, {len(a.probes)} probes, {sum(reports.values())} closed; {len(loaded)} recursive, {inherited} exact previous. Receipt {sha(dest/'receipt.json')}")
