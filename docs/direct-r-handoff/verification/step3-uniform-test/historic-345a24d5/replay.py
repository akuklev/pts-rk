"""Recheck the sealed numeral and separation tests over the warm optional Hw build."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="fresh private build directory")
parser.add_argument("--hw-source", type=Path,
                    default=Path("_build/hw-nov30/work/roots/repository/rocq"))
parser.add_argument("--baseline", type=Path, default=Path("_build/hw-nov30/combined-fixed-0"))
args = parser.parse_args()
here = Path(__file__).resolve().parent
pins = json.loads((here / "pins.json").read_text())
cache = args.baseline.resolve() / "_build/default"
work = args.output.resolve()
work.mkdir(parents=True, exist_ok=False)
switch = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
rocq = switch / "bin/rocq"
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch / "lib"))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verified(path, expected):
    if sha(path) != expected:
        raise SystemExit(f"Pin differs for {path}")

maps = []
for logical in pins["libraries"]:
    maps.extend(["-Q", str(cache / logical), logical])
for obj, expected in pins["cached_objects"].items():
    verified(cache / obj, expected)
for logical in dict.fromkeys(path.split("/")[0] for path in pins["sources"]):
    folder = work / logical
    folder.mkdir()
    maps.extend(["-Q", str(folder), logical])

steps = []
def run(label, command):
    start = datetime.now(timezone.utc).isoformat()
    log = work / f"{label}.log"
    with log.open("wb") as out:
        ret = subprocess.run(command, cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT)
    steps.append(dict(stage=label, start=start, end=datetime.now(timezone.utc).isoformat(),
                      command=[str(arg) for arg in command], exit=ret.returncode, log_sha256=sha(log)))
    (work / "stages.json").write_text(json.dumps(steps, indent=2) + "\n")
    if ret.returncode:
        raise SystemExit(log.read_text()[-3000:])
    return log

run("version", [rocq, "--version"])
objects = {}
reports = 0
for name, expected in pins["sources"].items():
    path = Path(name)
    source = (args.hw_source / path.name if path.parent.name == "Hw" else here.parent / path)
    verified(source, expected)
    shutil.copyfile(source, work / path)
    log = run(path.stem, [rocq, "compile", "-q", *maps, path])
    if path.parent.name == "UniformTest":
        outputs = len(re.findall(r"^Closed under the global context$", log.read_text(), re.M))
        if outputs != len(re.findall(r"^Print Assumptions ", source.read_text(), re.M)):
            raise SystemExit(f"Incomplete closed-assumption report for {path}")
        reports += outputs
    objects[name] = sha((work / path).with_suffix(".vo"))

# Check complete dependency closures of the fresh modules and compare the assumption context.
targets = [name[:-2].replace("/", ".") for name in pins["sources"]]
kernel = run("kernel", [rocq, "check", "-o", "-bytecode-compiler", "yes", *maps,
                        *targets])
kernel_text = kernel.read_text()
checked = set(re.findall(r"Checking library:\s*([\w.]+)", kernel_text))
if (set(targets) - checked) or "Modules were successfully checked" not in kernel_text:
    raise SystemExit(f"Missing direct library checks: {sorted(set(targets) - checked)}")
baseline_log = args.baseline.resolve() / "kernel.log"
verified(baseline_log, pins["baseline_kernel_sha256"])
def context(text):
    return text.split("CONTEXT SUMMARY", 1)[1].strip()
if context(kernel_text) != context(baseline_log.read_text()):
    raise SystemExit("Recursive assumption context differs from the accepted fixed-level baseline")
(work / "context.txt").write_text("CONTEXT SUMMARY" + kernel_text.split("CONTEXT SUMMARY", 1)[1])
summary = dict(checked_targets=targets, closed_test_reports=reports, objects=objects,
               recursive_libraries=len(checked), baseline_context_matches=True,
               pins_sha256=sha(here / "pins.json"), kernel_log_sha256=sha(kernel))
(work / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
print(f"{len(targets)} fresh modules, {len(checked)} recursive libraries, {reports} closed test reports")
