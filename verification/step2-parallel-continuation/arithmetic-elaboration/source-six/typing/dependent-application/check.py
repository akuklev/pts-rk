"""Focused Rocq 9.2 replay in the accepted original-application closure."""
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
import time

package = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
base = package.parent / "shifted-application"
newest = package.parent / "newest"
library = "ManuscriptDependentApplication"
modules = {"Action": 2, "Family": 2, "Source": 1, "Write": 1, "Children": 2, "High": 1}
sources = repo / "theories/self_consistency/manuscript_step2/arithmetic_elaboration/source_six/typing/dependent_application"
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))


def read(path):
    return json.loads(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(stage, argv):
    log = work / (stage + ".log")
    start = time.time()
    with log.open("wb") as stream:
        r = subprocess.run(argv, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
    save(log.with_suffix(".json"), dict(argv=argv, cwd=str(work), start=start, end=time.time(), exit=r.returncode))
    if r.returncode:
        raise RuntimeError(log.read_text()[-2500:])
    return log



parents = {}
prior = set()
pristine = None
for parent in [newest, base]:
    receipt = read(parent/"receipt.json")
    assert receipt["uncovered"] == 0
    assert sha(parent/"evidence.tar.gz") == receipt["archive_sha256"]
    parents[parent.name] = sha(parent/"receipt.json")
    with tarfile.open(parent/"evidence.tar.gz") as tar:
        prior.update(json.loads(tar.extractfile("inputs.json").read()).values())
        footer = tar.extractfile("kernel.log").read().split(b"CONTEXT SUMMARY", 1)[1]
        assert hashlib.sha256(b"CONTEXT SUMMARY" + footer).hexdigest() == receipt["pristine_footer_sha256"]
        assert pristine is None or footer == pristine
        pristine = footer
        flags = json.loads(tar.extractfile("loadpath.json").read())
existing = len(sys.argv) == 2
work = Path(sys.argv[1]).resolve() if existing else Path(tempfile.mkdtemp(prefix="dependent-app-", dir=Path(receipt["work"]).parent))
root = work / library
root.mkdir(exist_ok=True)
flags += ["-Q", str(root), library]
if existing:
    assert flags == read(work/"loadpath.json")
else:
    save(work/"loadpath.json", flags)
objects = {}
evidence = []
for name, reports in modules.items():
    path = root / (name + ".v")
    argv = ["rocq", "compile", "-time", "-q", *flags, str(path)]
    if existing:
        log = sorted(work.glob("*-"+name+".log"))[-1]
    else:
        shutil.copyfile(sources/path.name, path)
        log = run("compile-"+name, argv)
    command = read(log.with_suffix(".json"))
    assert command["argv"] == argv and command["exit"] == 0
    assert sha(path) == sha(sources/path.name)
    assert log.read_text().splitlines().count("Closed under the global context") == reports
    evidence.extend([path, log, log.with_suffix(".json")])
    objects[library+"."+name] = sha(path.with_suffix(".vo"))
shutil.copyfile(package/"Interface.v", root/"Interface.v")
run("version", ["rocq", "--version"])
signature = run("signature", ["rocq", "compile", "-q", *flags, str(root/"Interface.v")])
assert all(name in signature.read_text() for name in ("Action.value", "Family.build", "Source.formation", "Write.from_children",
                                                        "Children.operator", "Children.operand", "High.from_sites"))
kernel = run("kernel", ["rocq", "check", "-o", "-bytecode-compiler", "yes", *flags,
             "Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder", *[arg for mod in objects for arg in ("-norec", mod)]])
log = kernel.read_bytes()
assert b"Modules were successfully checked" in log and log.count(b"CONTEXT SUMMARY") == 1
assert log.split(b"CONTEXT SUMMARY", 1)[1] == pristine
entries = re.findall(r"^\[intern (.+?\.vo) \.\.\.", log.decode(), re.M)
assert len(entries) == len(set(entries))
loaded = {p: sha(Path(p)) for p in entries}
checked = set(re.findall(r"^Checking library: (\S+)", log.decode(), re.M))
assert set(objects) <= checked
uncovered = {p: d for p,d in loaded.items() if d not in prior and d not in objects.values()}
assert not uncovered, uncovered
save(work/"inputs.json", loaded)
shutil.copyfile(signature, package/"signatures.txt")
with tarfile.open(package/"evidence.tar.gz", "w:gz") as tar:
    for path in evidence:
        tar.add(path, arcname=path.name)
    for stage in ("version", "kernel", "signature"):
        for suffix in (".log", ".json"):
            path = work/(stage+suffix)
            tar.add(path, arcname=path.name)
    for path in (work/"inputs.json", work/"loadpath.json", Path(__file__), package/"Interface.v", sources/"dune"):
        tar.add(path, arcname=path.name)
save(package/"receipt.json", dict(work=str(work), version=(work/"version.log").read_text().strip(),
     closed=modules, loaded=len(loaded), prior_matching=sum(h in prior for h in loaded.values()),
     directly_checked=objects, kernel_checked=len(checked), uncovered=len(uncovered),
     pristine_footer_sha256=receipt["pristine_footer_sha256"], source_sha256={k:sha(sources/(k+".v")) for k in modules},
     parent_receipts_sha256=parents, signatures_sha256=sha(package/"signatures.txt"),
     archive_sha256=sha(package/"evidence.tar.gz")))
print("PASS", len(loaded), "loaded", flush=True)
