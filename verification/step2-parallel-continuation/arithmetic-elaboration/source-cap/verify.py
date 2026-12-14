"""Check the funded physical source-to-degree-cap packet on its two actual tagged wires."""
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
base = repo / "_build/nov30-typed-terminal-accept"
work = Path(tempfile.mkdtemp(prefix="source-cap-audit-", dir=sys.argv[1])).resolve()
print(work, flush=True)
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")
def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def stage(name, args):
    cmd = list(map(str, args))
    log = work / (name + ".log")
    start = now()
    with log.open("wb") as out:
        rc = subprocess.run(cmd, cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT).returncode
    save(work / (name + ".json"), dict(argv=cmd, cwd=str(work), start=start, end=now(), exit=rc, sha256=sha(log)))
    if rc:
        raise RuntimeError(log.read_text()[-1800:])
    return log
def footer(log):
    content = log.read_bytes()
    assert content.count(b"CONTEXT SUMMARY")==1 and b"Modules were successfully checked" in content
    return content[content.index(b"CONTEXT SUMMARY"):]
flags = json.loads((package/"loadpath.json").read_text())
source = work/"source"
descent = work/"descent"
source.mkdir()
descent.mkdir()
flags += ["-Q",str(source),"ManuscriptArithmeticElaboration","-Q",str(descent),"ManuscriptDegreeDescent"]
names = ["DegreeCaps","CapPrices","SourceCapRows","SourceCapPacket","SourceCapStep","SourceCapInduction","SourceCapRoot"]
sources = json.loads((package/"sources.json").read_text())
paths = {}
for i,name in enumerate(names):
    path = (descent if i<2 else source)/(name+".v")
    area = "arithmetic_pass/descent" if i<2 else "arithmetic_elaboration"
    shutil.copyfile(repo/"theories/self_consistency/manuscript_step2"/area/path.name,path)
    assert sources[name]==sha(path)
    paths[name]=path
for tool, arg in [("rocq", "--version"), ("dune", "--version"), ("ocamlc", "-version")]:
    stage(tool, [tool,arg])
reports = ["DegreeCaps.install","CapPrices.funded","SourceCapRows.from_ready","SourceCapRows.from_children",
           "SourceCapPacket.read","SourceCapStep.build","SourceCapInduction.cases","SourceCapInduction.from_tree",
           "SourceCapRoot.measured","SourceCapRoot.from_original"]
closed = {}
for name in names:
    path = paths[name]
    log = stage("compile-"+name,["rocq","compile","-q",*flags,path])
    closed[name]=log.read_text().splitlines().count("Closed under the global context")
    assert closed[name]==path.read_text().count("Print Assumptions ")>0
probe = work/"Probe.v"
probe.write_text("From ManuscriptDegreeDescent Require DegreeCaps CapPrices.\nFrom ManuscriptArithmeticElaboration Require "+" ".join(names[2:])+".\n"+
                 "".join(f"Check {x}.\nPrint Assumptions {x}.\n" for x in reports))
probe_log = stage("probes",["rocq","repl","-batch","-q",*flags,"-l",probe])
assert probe_log.read_text().splitlines().count("Closed under the global context")==len(reports)
build = work/"pristine-build"
stage("pristine-build", ["dune","build","--cache=disabled","--root",base/"upstream-sources","--build-dir",build,"theories/Ranks.vo"])
check = ["rocq","check","-o","-bytecode-compiler","yes"]
ref = stage("pristine", [*check,"-Q",build/"default/theories","PTSrk","PTSrk.Ranks"])
candidate = stage("kernel", [*check,*flags,"ManuscriptArithmeticElaboration.SourceCapRoot"])
assert footer(candidate)==footer(ref)==(base/"pristine-footer.txt").read_bytes()
def inventory(log):
    output = log.read_text()
    checked = set(re.findall(r"^Checking library: (\S+)",output,re.M))
    objects = {Path(p) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",output,re.M)}
    assert len(objects)==len(checked)>0
    return checked,{str(p):sha(p) for p in sorted(objects)}
checked,inputs = inventory(candidate)
assert all((("ManuscriptDegreeDescent." if i<2 else "ManuscriptArithmeticElaboration.")+n) in checked and str(paths[n].with_suffix(".vo")) in inputs for i,n in enumerate(names))
save(work/"inputs.json",inputs)
save(work/"checked.json",sorted(checked))
package_log = package/"evidence.tar.gz"
with tarfile.open(package_log,"w:gz") as tar:
    for path in list(sorted(work.iterdir()))+list(paths.values()):
        if path.suffix in {".v",".log",".json"}:
            tar.add(path,arcname=path.name)
save(package/"receipt.json",dict(work=str(work),platform=sys.platform,sources=sources,
     compile_reports=closed,loadpath_sha256=sha(package/"loadpath.json"),probes=reports,fully_checked=len(inputs),pristine_checked=len(inventory(ref)[0]),
     pristine_revision=(base/"upstream-revision.log").read_text().strip(),
     pristine_footer_sha256=hashlib.sha256(footer(ref)).hexdigest(),inputs_sha256=sha(work/"inputs.json"),
     driver_sha256=sha(Path(__file__)),evidence_sha256=sha(package_log)))
print("PASS",len(checked),flush=True)
