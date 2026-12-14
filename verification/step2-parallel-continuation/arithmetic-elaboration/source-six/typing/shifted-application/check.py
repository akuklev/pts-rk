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
base = package.parent / "newest"
donor = package.parents[2] / "source-pass/assignments/chosen-replay"
donor_objects = repo / "_build/source-weakening-dev/product-acceptance/objects"
library = "ManuscriptShiftedApplication"
modules = {"Cut": 2, "Write": 3, "Product": 2}
sources = repo / "theories/self_consistency/manuscript_step2/arithmetic_elaboration/source_six/typing/shifted_application"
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


application, product = read(base/"receipt.json"), read(donor/"receipt.json")
assert application["uncovered"] == 0 and product["context_matches"]
assert product["context_sha256"] == application["pristine_footer_sha256"]
assert sha(base/"evidence.tar.gz") == application["archive_sha256"]
assert sha(donor/"evidence.tar.gz") == product["evidence_sha256"]
with tarfile.open(base/"evidence.tar.gz") as tar:
    prior = set(json.loads(tar.extractfile("inputs.json").read()).values())
    flags = json.loads(tar.extractfile("loadpath.json").read())
    pristine = tar.extractfile("kernel.log").read().split(b"CONTEXT SUMMARY", 1)[1]
with tarfile.open(donor/"evidence.tar.gz") as tar:
    product_objects = json.loads(tar.extractfile("candidate-objects.json").read())
existing = len(sys.argv) == 2
work = Path(sys.argv[1]).resolve() if existing else Path(tempfile.mkdtemp(prefix="shifted-app-", dir=Path(application["work"]).parent))
root = work / library
root.mkdir(exist_ok=True)
pins = {}
for ns, names in [("ManuscriptAssignmentWeakening", ["Graft", "Constructor", "ShiftNodes", "SelectedProduct"]),
                  ("ManuscriptSourceAssignments", ["ProductTags"])]:
    path = work / "extras" / ns
    path.mkdir(parents=True, exist_ok=True)
    flags += ["-Q", str(path), ns]
    for name in names:
        obj = path / (name + ".vo")
        if not existing:
            shutil.copyfile(donor_objects/ns/obj.name, obj)
        digest = sha(obj)
        assert product_objects[ns+"."+name] == digest
        pins[ns+"."+name] = digest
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
assert all(name in signature.read_text() for name in ("Write.from_outside", "Write.from_root", "Product.from_children",
                                                        "Product.for_site", "Write.from_provenance"))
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
assert set(loaded.values()) == (set(loaded.values()) & prior) | set(objects.values()) | set(pins.values())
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
     selected_product_objects=pins, directly_checked=objects, kernel_checked=len(checked), uncovered=0,
     pristine_footer_sha256=product["context_sha256"], source_sha256={k:sha(sources/(k+".v")) for k in modules},
     application_receipt_sha256=sha(base/"receipt.json"), selected_product_receipt_sha256=sha(donor/"receipt.json"),
     signatures_sha256=sha(package/"signatures.txt"), archive_sha256=sha(package/"evidence.tar.gz")))
print("PASS", len(loaded), "loaded", flush=True)
