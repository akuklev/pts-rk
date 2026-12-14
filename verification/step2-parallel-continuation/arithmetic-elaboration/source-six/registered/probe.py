"""Probe the user-facing imports directly against the registered Dune objects."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

package = Path(__file__).resolve().parent
repo = Path.cwd()
build = Path(sys.argv[1]).resolve()/"default"
info = json.loads(Path(sys.argv[2]).read_text())
prefix = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"), ROCQLIB=str(prefix/"lib/coq"),
           ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
paths={}
for dune in (repo/"theories").rglob("dune"):
    match=re.search(r"\(rocq\.theory\s+\(name\s+([^\s)]+)",dune.read_text())
    if match and match[1] in info["libraries"]:
        paths[match[1]]=build/dune.parent.relative_to(repo)
assert set(paths)==set(info["libraries"])
flags=[s for n,d in sorted(paths.items(),key=lambda it:len(it[1].parts)) for s in ("-Q",str(d),n)]
cmd=["rocq","repl","-q","-batch",*flags,"-l",str(package/"Probe.v")]
start=datetime.datetime.now(datetime.timezone.utc).isoformat()
log=Path(sys.argv[3]).resolve()
with log.open("w")as out:
    result=subprocess.run(cmd,env=env,stdout=out,stderr=subprocess.STDOUT,cwd=log.parent)
end=datetime.datetime.now(datetime.timezone.utc).isoformat()
if result.returncode:
    raise RuntimeError(log.read_text()[-1200:])
reported=log.read_text().splitlines().count("Closed under the global context")
assert reported==3
with tarfile.open(package/"normal-probe.tar.gz","w:gz")as archive:
    archive.add(log,arcname="reports.log")
    archive.add(package/"Probe.v",arcname="Probe.v")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
(package/"normal-probe.json").write_text(json.dumps(dict(command=cmd,start=start,end=end,exit=result.returncode,
    closed=reported,source_sha256=sha(package/"Probe.v"),log_sha256=sha(log),archive_sha256=sha(package/"normal-probe.tar.gz")),indent=2)+"\n")
print("PASS",reported,flush=True)
