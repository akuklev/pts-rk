"""Fresh single-job source and kernel check over the pinned optional Hw cache."""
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
parser.add_argument("output", type=Path)
parser.add_argument("--baseline", type=Path, default=Path("_build/hw-nov30/combined-fixed-0"))
parser.add_argument("--hw-source", type=Path, default=Path("_build/hw-nov30/work/roots/repository/rocq"))
args = parser.parse_args()
here = Path(__file__).resolve().parent
work = args.output.resolve()
work.mkdir(parents=True, exist_ok=False)
switch = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
rocq = switch / "bin/rocq"
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch / "lib"))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify(path, expected):
    actual = sha(path)
    if actual != expected:
        raise SystemExit(f"Pin differs for {path}: {actual}")

pins = json.loads((here / "pins.json").read_text())
old_pins = here.parent / "UniformTest/pins.json"
verify(old_pins, pins["predecessor_pins_sha256"])
prior = json.loads(old_pins.read_text())
baseline = args.baseline.resolve()
cache = baseline / "_build/default"
maps = []
for logical in prior["libraries"]:
    maps.extend(["-Q", str(cache / logical), logical])
for path, digest in prior["cached_objects"].items():
    verify(cache / path, digest)

targets = []
for path, digest in (prior["sources"] | pins["extra"]).items():
    source = here.parent / path
    lib = source.parent.name
    if lib == "Readback":
        lib = "UniformReadback"
    if lib == "Hw":
        source = args.hw_source / source.name
    verify(source, digest)
    folder = work / lib
    if not folder.exists():
        folder.mkdir()
        maps.extend(["-Q", str(folder), lib])
    local = folder / source.name
    shutil.copyfile(source, local)
    targets.append((f"{lib}.{local.stem}", local, digest))

steps = []
def run(label, cmd):
    command = [str(x) for x in cmd]
    start = datetime.now(timezone.utc).isoformat()
    log = work / f"{label}.log"
    with log.open("wb") as out:
        ret = subprocess.run(command, cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT)
    steps.append(dict(stage=label, command=command, start=start,
                      end=datetime.now(timezone.utc).isoformat(), exit=ret.returncode, log_sha256=sha(log)))
    (work / "stages.json").write_text(json.dumps(steps, indent=2) + "\n")
    if ret.returncode:
        raise SystemExit(log.read_text()[-3000:])
    return log.read_text()

version = run("version", [rocq, "--version"]).strip()
reports = {}
objects = {}
for name, local, digest in targets:
    output = run(name, [rocq, "compile", "-q", *maps, local])
    actual = output.splitlines().count("Closed under the global context")
    if actual != len(re.findall(r"^Print Assumptions ", local.read_text(), re.M)):
        raise SystemExit(f"Incomplete closed reports in {name}")
    reports[name] = actual
    objects[name] = sha(local.with_suffix(".vo"))
names = [name for name, _, _ in targets]
output = run("kernel", [rocq, "check", "-o", "-bytecode-compiler", "yes", *maps, *names])
checked = set(re.findall(r"Checking library:\s*([\w.]+)", output))
if set(names) - checked or "Modules were successfully checked" not in output:
    raise SystemExit("Recursive coverage incomplete")
context = work / "context.txt"
context.write_text("CONTEXT SUMMARY" + output.split("CONTEXT SUMMARY", 1)[1])
verify(context, pins["pristine_context_sha256"])
result = dict(version=version, closed=reports, fresh=len(targets), recursive=len(checked),
              source_sha256={n: d for n, _, d in targets}, object_sha256=objects,
              pins_sha256=sha(here / "pins.json"), pristine_context_sha256=sha(context),
              kernel_log_sha256=steps[-1]["log_sha256"], stages_sha256=sha(work / "stages.json"))
(work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"{len(targets)} fresh modules, {len(checked)} recursive libraries, {sum(reports.values())} closed reports")
