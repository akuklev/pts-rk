"""Rebuild the optional EA proof bridge from pinned Hw sources and check its kernel closure."""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--hw-rocq", required=True, type=Path, help="Hw repository rocq source directory")
parser.add_argument("--pts-theories", required=True, type=Path, help="built PTS theories, or a joined root containing PTSrk/")
parser.add_argument("--output", required=True, type=Path, help="fresh directory for all writes and logs")
args = parser.parse_args()
src = Path(__file__).resolve().parent
work = args.output.resolve()
work.mkdir(parents=True, exist_ok=False)
hw, bridge, subcut = (work / x for x in ("Hw", "PTSHw", "subcut"))
for directory in (hw, bridge, subcut):
    directory.mkdir()
objects = args.pts_theories.resolve()
if (objects / "PTSrk/SelfConsistency").is_dir():
    bindings = ["-Q", str(objects), ""]
else:
    bindings = ["-Q", str(objects), "PTSrk"]
    for sub, logical in (("Interpretation_of_R", "Interpretation_of_R"),
                         ("CombinatoryLogic-rk", "PTSrk.Combinatory"),
                         ("NormalizationComplexity", "PTSrk.NormalizationComplexity"),
                         ("self_consistency", "PTSrk.SelfConsistency")):
        bindings.extend(["-Q", str(objects / sub), logical])
bindings += ["-Q", str(hw), "Hw", "-Q", str(bridge), "PTSHw", "-Q", str(subcut), "PTSrk.SelfConsistency"]
stages = []

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def run(stage, command):
    start = datetime.now(timezone.utc).isoformat()
    log = work / (stage + ".log")
    with log.open("w") as out:
        result = subprocess.run(command, stdout=out, stderr=subprocess.STDOUT, cwd=work)
    stages.append(dict(stage=stage, command=command, start_utc=start, end_utc=datetime.now(timezone.utc).isoformat(),
                       exit=result.returncode, log=log.name, sha256=digest(log)))
    (work / "stages.json").write_text(json.dumps(stages, indent=2) + "\n")
    if result.returncode:
        raise SystemExit(log.read_text()[-3000:])
    return log

def compile_source(source, destination, pin=None):
    if pin and digest(source) != pin:
        raise SystemExit(f"Source differs from its pin: {source}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    run("compile-" + destination.stem, ["rocq", "compile", "-q", *bindings, str(destination)])

run("version", ["rocq", "--version"])
for name, pin in json.loads((src / "hw-inputs.json").read_text()).items():
    compile_source(args.hw_rocq / name, hw / name, pin)
for name in ("HWArithmetic", "HWContext", "HWEquality", "HWDeduction", "HWFunctionalTarget"):
    compile_source(src / (name + ".v"), bridge / (name + ".v"))
compile_source(src.parent / "ArithmeticCheckerSubcut.v", subcut / "ArithmeticCheckerSubcut.v")
log = run("kernel", ["rocq", "check", *bindings, "PTSHw.HWFunctionalTarget", "PTSrk.SelfConsistency.ArithmeticCheckerSubcut"])
with log.open("rb") as reader, gzip.open(work / "kernel.log.gz", "wb") as writer:
    shutil.copyfileobj(reader, writer)
modules = [p for root in (hw, bridge, subcut) for p in root.rglob("*.v")]
summary = dict(input_sources={str(p.relative_to(work)): digest(p) for p in sorted(modules)},
               kernel_libraries=sum("Checking library:" in line for line in log.read_text().splitlines()),
               kernel_success="Modules were successfully checked" in log.read_text(),
               reports={p.stem:p.read_text().count("Closed under the global context") for p in sorted(work.glob("compile-*.log")) if p.stem.startswith(("compile-HW","compile-ArithmeticCheckerSubcut"))},
               rocq=(work / "version.log").read_text().strip())
(work / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps({k:v for k,v in summary.items() if k != "input_sources"},indent=2))
