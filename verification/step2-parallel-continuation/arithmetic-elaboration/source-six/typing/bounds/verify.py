"""Check both numerical-bound roots recursively against fresh pristine ranks."""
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
build = Path(sys.argv[1]).resolve() / "default/theories"
work = Path(tempfile.mkdtemp(prefix="formation-credit-", dir=sys.argv[2])).resolve()
print(work, flush=True)
src = repo / "theories/self_consistency/manuscript_step2/arithmetic_elaboration/source_six/typing/bounds"
pin = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{pin}/bin:{os.environ['PATH']}", OCAMLPATH=str(pin/"lib"),
           ROCQLIB=str(pin/"lib/coq"), ROCQRUNTIMELIB=str(pin/"lib/rocq-runtime"))
original = repo / "_build/nov30-typed-terminal-accept"
units = ["FormationBound", "HeightCredit", "Unavoidable"]
flags = ["-Q", build, "PTSrk", "-Q", build/"self_consistency", "PTSrk.SelfConsistency",
         "-Q", work, "ManuscriptFormationBounds"]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(name, command):
    argv = list(map(str, command))
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    log = work/(name+".log")
    with log.open("wb") as out:
        rc = subprocess.run(argv, env=env, cwd=work, stdout=out, stderr=subprocess.STDOUT).returncode
    (work/(name+".json")).write_text(json.dumps(dict(argv=argv, cwd=str(work), exit=rc, start=start,
        end=datetime.datetime.now(datetime.timezone.utc).isoformat(), sha256=sha(log)), indent=2)+"\n")
    if rc:
        raise RuntimeError(log.read_text()[-1800:])
    return log

def inventory(log):
    body = log.read_text()
    assert "Modules were successfully checked" in body and body.count("CONTEXT SUMMARY")==1
    paths = [Path(p) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.", body, re.M)]
    checked = re.findall(r"^Checking library: (\S+)", body, re.M)
    assert paths and len(set(paths)) == len(paths) == len(set(checked)) == len(checked)
    return {str(p): sha(p) for p in paths}, body[body.index("CONTEXT SUMMARY"):]

run("version", ["rocq","--version"])
reports = {}
for unit in units:
    source = work/(unit+".v")
    shutil.copyfile(src/source.name, source)
    log = run("compile-"+unit, ["rocq","compile","-q",*flags,source])
    count = log.read_text().splitlines().count("Closed under the global context")
    assert count > 0 and count == source.read_text().count("Print Assumptions ") and "Axioms:" not in log.read_text()
    reports[unit] = count
run("pristine-build", ["dune","build","--cache=disabled","--root",original/"upstream-sources",
    "--build-dir",work/"pristine-build","theories/Ranks.vo"])
checker = ["rocq","check","-o","-bytecode-compiler","yes"]
previous, footer = inventory(run("pristine", [*checker,"-Q",work/"pristine-build/default/theories","PTSrk","PTSrk.Ranks"]))
assert footer.encode() == (original/"pristine-footer.txt").read_bytes()
checked, actual = inventory(run("kernel", [*checker,*flags,*["ManuscriptFormationBounds."+u for u in units]]))
assert actual == footer
for u in units:
    assert str(work/(u+".vo")) in checked
(work/"inputs.json").write_text(json.dumps(checked,indent=2)+"\n")
archive = package/"evidence.tar.gz"
with tarfile.open(archive,"w:gz") as tar:
    for path in sorted(work.iterdir()):
        if path.suffix in {".json",".v",".log"}:
            tar.add(path,arcname=path.name)
    tar.add(Path(__file__),arcname="verify.py")
receipt = dict(compiler= (work/"version.log").read_text().strip(),work=str(work),reports=reports,
    sources={u:sha(work/(u+".v")) for u in units},kernel_checked=len(checked),pristine_checked=len(previous),
    pristine_footer_sha256=hashlib.sha256(footer.encode()).hexdigest(),inputs_sha256=sha(work/"inputs.json"),
    evidence_sha256=sha(archive),driver_sha256=sha(Path(__file__)))
(package/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("PASS", len(checked), flush=True)
