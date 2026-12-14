"""Check the physical source tagging/scope induction and one-degree pass against the pinned macOS source libraries."""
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
repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
package = here.parent.parent / "source-induction"
work = Path(tempfile.mkdtemp(prefix="source-pass-", dir=sys.argv[1])).resolve()
print(work, flush=True)
src = work / "src"
src.mkdir()
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
    return json.loads(p.read_bytes())
def save(p, data):
    p.write_text(json.dumps(data,indent=2)+"\n")
def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def stage(name, cmd):
    cmd = list(map(str,cmd))
    log = work/(name+".log")
    start = now()
    with log.open("wb") as out:
        code = subprocess.run(cmd,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT).returncode
    save(work/(name+".json"),dict(command=cmd,cwd=str(work),start=start,end=now(),
                                   exit=code,log_sha256=sha(log)))
    if code:
        raise RuntimeError(str(log)+"\n"+log.read_text()[-2000:])
    return log
def summary(log):
    raw = log.read_bytes()
    assert raw.count(b"CONTEXT SUMMARY")==1
    return raw[raw.index(b"CONTEXT SUMMARY"):]
prior = read(package/"acceptance.json")
assert prior["uncovered"]==0 and sha(package/"evidence.tar.gz")==prior["evidence_sha256"]
assert sha(package/"loadpath.json")==prior["loadpath_sha256"]
with tarfile.open(package/"evidence.tar.gz") as archive:
    data = archive.extractfile("inputs.json").read()
    assert hashlib.sha256(data).hexdigest()==prior["inputs_sha256"]
    old = set(json.loads(data).values())
former_package = here.parent/"macos"
former = read(former_package/"acceptance.json")
assert former["uncovered"]==0 and sha(former_package/"evidence.tar.gz")==former["evidence_sha256"]
with tarfile.open(former_package/"evidence.tar.gz") as archive:
    data = archive.extractfile("inputs.json").read()
    assert hashlib.sha256(data).hexdigest()==former["inputs_sha256"]
    old.update(json.loads(data).values())
base = repo/"_build/rocq-dev-step2-receiving/default/theories/self_consistency/manuscript_step2"
flags = read(package/"loadpath.json")
for path, name in [(Path(prior["scratch"]),"SourceInduction"),
                   (base/"arithmetic_decoration","ManuscriptArithmeticDecoration"),
                   (base/"arithmetic_equations","ManuscriptArithmeticEquations"),
                   (Path("/private/tmp/pts-rk-typed-rows"),"ManuscriptArithmeticTyping"),
                   (base/"arithmetic_pass","ManuscriptArithmeticPass"),
                   (Path(former["directory"])/"src","ManuscriptArithmeticElaboration"),
                   (src,"ManuscriptArithmeticElaboration")]:
    flags.extend(["-Q",str(path),name])
plan = read(here/"sources.json")
names = ["PassScopes","PassScopePacket","PassScopeStep","PassScopeInduction","PassDepth","PassUse","SourcePass","AtInput","PacketPass","ScheduledPass"]
assert len(plan)==len(names)
start = now()
for tool, arg in [("rocq","--version"),("dune","--version"),("ocamlc","-version")]:
    stage(tool,[tool,arg])
pristine_src = Path(prior["scratch"])/"pristine"
build = work/"pristine-build"
stage("pristine-build",["dune","build","--root",pristine_src,"--build-dir",build,
                        "--cache=disabled","theories/Ranks.vo"])
pristine = stage("pristine",["rocq","check","-o","-bytecode-compiler","yes",
                              *flags[:12],"-Q",build/"default/theories","PTSrk","PTSrk.Ranks"])
assert hashlib.sha256(summary(pristine)).hexdigest()==prior["pristine_context_sha256"]
closed = {}
for name in names:
    unit = "ManuscriptArithmeticElaboration."+name
    source = src/(name+".v")
    shutil.copyfile(repo/"theories/self_consistency/manuscript_step2/arithmetic_elaboration"/source.name, source)
    assert sha(source)==plan[unit]
    log = stage("compile-"+name,["rocq","compile","-q",*flags,source])
    closed[unit] = log.read_text().splitlines().count("Closed under the global context")
    assert closed[unit]==source.read_text().count("Print Assumptions ")>0
theorems = ["PassScopes.from_children","PassScopeStep.build","PassScopeInduction.cases",
            "PassScopeInduction.from_tree","PassDepth.from_tree","PassUse.original_sort_pass","SourcePass.one_degree","SourcePass.from_tree","AtInput.from_tree","PacketPass.completed","ScheduledPass.scheduled"]
probe = work/"declarations.v"
probe.write_text("From ManuscriptArithmeticElaboration Require PassScopes PassScopeStep PassScopeInduction PassDepth PassUse SourcePass AtInput PacketPass ScheduledPass.\n"+"".join(
    f"Check {name}.\nPrint Assumptions {name}.\n" for name in theorems))
log = stage("endpoints",["rocq","repl","-batch","-q",*flags,"-l",probe])
assert log.read_text().splitlines().count("Closed under the global context")==len(theorems)
def kernel(label, roots):
    cmd = ["rocq","check","-o","-bytecode-compiler","yes",*flags,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"]
    for n in roots:
        cmd.extend(["-norec",n])
    log = stage(label,cmd)
    body = log.read_text()
    assert "Modules were successfully checked" in body and summary(log)==summary(pristine)
    checked = set(re.findall(r"^Checking library: (\S+)",body,re.M))
    paths = {Path(p) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",body,re.M)}
    assert set(roots)<=checked
    return checked,paths
roots = list(plan)
checked, paths = kernel("kernel",roots)
own = {src/(n+".vo") for n in names}
assert own<=paths
objects = {p:sha(p) for p in paths}
unseen = [p for p,h in objects.items() if p not in own and h not in old]
mounts = [(Path(flags[i+1]),flags[i+2]) for i in range(0,len(flags),3)]
extra = []
for p in unseen:
    _,_,root,ns = max((len(str(d)),i,d,ns) for i,(d,ns) in enumerate(mounts) if p.is_relative_to(d))
    extra.append(".".join([ns,*p.relative_to(root).with_suffix("").parts]).lstrip("."))
if extra:
    extra_checked, extra_paths = kernel("supplement",roots+sorted(extra))
    assert set(extra)<=extra_checked and extra_paths==paths
save(work/"inputs.json",{str(p):h for p,h in sorted(objects.items())})
result = dict(start=start,end=now(),root="ManuscriptArithmeticElaboration.ScheduledPass.scheduled",former_receipt_sha256=sha(former_package/"acceptance.json"),
    platform=sys.platform,rocq=(work/"rocq.log").read_text().strip(),sources=plan,closed_reports=closed,
    endpoints=theorems,loaded=len(objects),fresh_roots=roots,supplemental_checked=sorted(extra),
    other_matching_prior=len(paths)-len(own)-len(extra),uncovered=0,pristine_revision=prior["pristine_revision"],
    pristine_context_sha256=prior["pristine_context_sha256"],inputs_sha256=sha(work/"inputs.json"),
    prior_receipt_sha256=sha(package/"acceptance.json"),directory=str(work),driver_sha256=sha(Path(__file__)))
archive = here/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as tar:
    for p in sorted(work.iterdir()):
        if p.suffix in {".log",".json",".v"} and p.is_file():
            tar.add(p,arcname=p.name)
    for p in sorted(src.glob("*.v")):
        tar.add(p,arcname=p.name)
result.update(evidence_sha256=sha(archive),source_archive_sha256=sha(here/"sources.tar.gz"))
save(here/"acceptance.json",result)
print("PASS",len(paths),"covered,",len(extra),"supplemental",flush=True)
