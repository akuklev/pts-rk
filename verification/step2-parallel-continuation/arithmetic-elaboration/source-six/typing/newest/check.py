"""One-job delta check over the accepted application and comparison closures."""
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
base = package.parent / "rules"
app = base / "application"
lib = "ManuscriptNewestApplication"
source = repo / "theories/self_consistency/manuscript_step2/arithmetic_elaboration/source_six/typing/newest"
modules = {"Physical": 2, "RootBudget": 1, "SelectedCut": 1, "Write": 3}
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def run(stage, argv):
    log = work / (stage + ".log")
    start = datetime.now(timezone.utc).isoformat()
    with log.open("wb") as stream:
        result = subprocess.run(argv, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
    save(log.with_suffix(".json"), dict(argv=argv, cwd=str(work), start=start,
         end=datetime.now(timezone.utc).isoformat(), exit=result.returncode, log_sha256=sha(log)))
    if result.returncode:
        raise RuntimeError(log.read_text()[-3000:])
    return log


application, comparison = read(app / "receipt.json"), read(base / "receipt.json")
assert application["uncovered"] == comparison["uncovered"] == 0
assert sha(base / "receipt.json") == application["parent_receipt_sha256"]
assert sha(base / "evidence.tar.gz") == comparison["evidence_sha256"]
assert sha(app / "evidence.tar.gz") == application["archive_sha256"]
with tarfile.open(base / "evidence.tar.gz") as tar:
    flags = json.loads(tar.extractfile("loadpath.json").read())
    pristine = tar.extractfile("pristine.log").read().split(b"CONTEXT SUMMARY", 1)[1]
with tarfile.open(app / "evidence.tar.gz") as tar:
    prior = set(json.loads(tar.extractfile("inputs.json").read()).values())
    assert len(prior) == application["loaded"]
app_dir = Path(application["work"])
assert sha(app_dir / "ApplicationBridge.vo") == application["object_sha256"]
flags += ["-Q", str(app_dir), "ManuscriptSourceWrites"]
reuse = len(sys.argv) == 2
work = Path(sys.argv[1]).resolve() if reuse else Path(tempfile.mkdtemp(prefix="newest-", dir=app_dir.parent))
units = work / lib
units.mkdir(exist_ok=True)
pins = read(package / "pins.json")
for namespace in ["ManuscriptFormationGraph", "ManuscriptFormationDepth", "ManuscriptArithmeticDecoration"]:
    target = work / "extras" / namespace
    target.mkdir(parents=True, exist_ok=True)
    flags += ["-Q", str(target), namespace]
    for unit, pin in pins.items():
        ns, name = unit.split(".")
        if ns != namespace:
            continue
        path = target / (name + ".vo")
        if not reuse:
            shutil.copyfile(repo / pin["object_path"], path)
        assert sha(path) == pin["object_sha256"]
        assert sha(repo / pin["source_path"]) == pin["source_sha256"]
flags += ["-Q", str(units), lib]
if reuse:
    assert flags == read(work / "loadpath.json")
else:
    save(work / "loadpath.json", flags)
evidence = []
objects = {}
for name, reports in modules.items():
    path = units / (name + ".v")
    argv = ["rocq", "compile", "-time", "-q", *flags, str(path)]
    if reuse:
        log = sorted(work.glob("*-" + name + ".log"))[-1]
    else:
        shutil.copyfile(source / path.name, path)
        log = run("compile-" + name, argv)
    command = read(log.with_suffix(".json"))
    assert command["argv"] == argv and command["exit"] == 0
    assert sha(path) == sha(source / path.name)
    assert log.read_text().splitlines().count("Closed under the global context") == reports
    evidence.extend([log, log.with_suffix(".json"), path])
    objects[lib + "." + name] = sha(path.with_suffix(".vo"))
shutil.copyfile(package / "Interface.v", units / "Interface.v")
run("version", ["rocq", "--version"])
signature = run("signature", ["rocq", "compile", "-q", *flags, str(units / "Interface.v")])
assert all(("Write." + name) in signature.read_text() for name in ("at_operand", "at_height", "from_original"))
selected = [name for name, pin in pins.items() if pin["object_sha256"] not in prior] + list(objects)
kernel = run("kernel", ["rocq", "check", "-o", "-bytecode-compiler", "yes", *flags,
             "Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder", *[arg for name in selected for arg in ("-norec", name)]])
log = kernel.read_bytes()
assert b"Modules were successfully checked" in log and log.count(b"CONTEXT SUMMARY") == 1
assert log.split(b"CONTEXT SUMMARY", 1)[1] == pristine
assert sha256(b"CONTEXT SUMMARY" + pristine).hexdigest() == comparison["pristine_footer_sha256"]
entries = re.findall(r"^\[intern (.+?\.vo) \.\.\.", log.decode(), re.M)
assert len(entries) == len(set(entries))
loaded = {p: sha(Path(p)) for p in entries}
checked = set(re.findall(r"^Checking library: (\S+)", log.decode(), re.M))
assert set(selected) <= checked
direct = {**{k: p["object_sha256"] for k, p in pins.items()}, **objects}
required = {direct[k] for k in selected}
assert required <= set(loaded.values())
assert set(loaded.values()) <= prior | required
save(work / "inputs.json", loaded)
with tarfile.open(package / "evidence.tar.gz", "w:gz") as tar:
    for path in evidence:
        tar.add(path, arcname=path.name)
    for name in ("version", "signature", "kernel"):
        for suffix in (".log", ".json"):
            path = work / (name + suffix)
            tar.add(path, arcname=path.name)
    for path in (work/"inputs.json", work/"loadpath.json", package/"Interface.v", source/"dune",
                 package/"pins.json", Path(__file__)):
        tar.add(path, arcname=path.name)
shutil.copyfile(signature, package / "signatures.txt")
save(package / "receipt.json", dict(work=str(work), focus="original application with newest-variable codomain",
     version=(work/"version.log").read_text().strip(), closed=modules, loaded=len(loaded),
     matching_prior=sum(h in prior for h in loaded.values()), directly_checked_delta=selected,
     kernel_checked=len(checked), uncovered=0, source_sha256={k:sha(source/(k+".v")) for k in modules},
     object_sha256=objects, parent_receipt_sha256=sha(app/"receipt.json"),
     pristine_footer_sha256=comparison["pristine_footer_sha256"], pins_sha256=sha(package/"pins.json"),
     signatures_sha256=sha(package/"signatures.txt"), archive_sha256=sha(package/"evidence.tar.gz")))
print("PASS", len(loaded), "loaded,", len(selected), "delta libraries checked", flush=True)
