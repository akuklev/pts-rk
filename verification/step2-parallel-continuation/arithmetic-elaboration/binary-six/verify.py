"""Replay the linked binary input, grade and written six-rule certificate."""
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
work = Path(tempfile.mkdtemp(prefix="binary-six-", dir=sys.argv[1])).resolve()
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
baseline = json.loads((base/"reports.json").read_text())["argv"]
flags = baseline[baseline.index("-Q"):baseline.index("-l")]
flags += ["-Q", str(work), "ManuscriptArithmeticElaboration"]
unit = "ManuscriptArithmeticElaboration.BinarySix"
source = work/"BinarySix.v"
shutil.copyfile(repo/"theories/self_consistency/manuscript_step2/arithmetic_elaboration/BinarySix.v", source)
for tool, arg in [("rocq", "--version"), ("dune", "--version"), ("ocamlc", "-version")]:
    stage(tool, [tool,arg])
compile_log = stage("compile", ["rocq", "compile", "-q", *flags, source.name])
reports = ["marked_grade","telescope_for","from_binary","grade_within_input","degree_within_input","written_head","root_is_input","sentinel_length"]
probe = work/"Probe.v"
probe.write_text("From ManuscriptArithmeticElaboration Require BinarySix.\n" +
                 "".join(f"Check BinarySix.{x}.\nPrint Assumptions BinarySix.{x}.\n" for x in reports))
probe_log = stage("probes", ["rocq","repl","-batch","-q",*flags,"-l",probe])
assert probe_log.read_text().splitlines().count("Closed under the global context")==len(reports)
assert compile_log.read_text().splitlines().count("Closed under the global context")==2
build = work/"pristine-build"
stage("pristine-build", ["dune","build","--cache=disabled","--root",base/"upstream-sources","--build-dir",build,"theories/Ranks.vo"])
check = ["rocq","check","-o","-bytecode-compiler","yes"]
ref = stage("pristine", [*check,"-Q",build/"default/theories","PTSrk","PTSrk.Ranks"])
candidate = stage("kernel", [*check,*flags,unit])
assert footer(candidate)==footer(ref)==(base/"pristine-footer.txt").read_bytes()
def inventory(log):
    output = log.read_text()
    checked = set(re.findall(r"^Checking library: (\S+)",output,re.M))
    objects = {Path(p) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",output,re.M)}
    assert len(objects)==len(checked)>0
    return checked,{str(p):sha(p) for p in sorted(objects)}
checked,inputs = inventory(candidate)
assert unit in checked and str(work/"BinarySix.vo") in inputs
save(work/"inputs.json",inputs)
save(work/"checked.json",sorted(checked))
package_log = package/"evidence.tar.gz"
with tarfile.open(package_log,"w:gz") as tar:
    for path in sorted(work.iterdir()):
        if path.suffix in {".v",".log",".json"}:
            tar.add(path,arcname=path.name)
save(package/"receipt.json",dict(work=str(work),platform=sys.platform,source_sha256=sha(source),
     compile_reports=2,probes=reports,fully_checked=len(inputs),pristine_checked=len(inventory(ref)[0]),
     pristine_revision=(base/"upstream-revision.log").read_text().strip(),
     pristine_footer_sha256=hashlib.sha256(footer(ref)).hexdigest(),inputs_sha256=sha(work/"inputs.json"),
     driver_sha256=sha(Path(__file__)),evidence_sha256=sha(package_log)))
print("PASS",len(checked),flush=True)
