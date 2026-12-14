"""Rebuild the hierarchy test and its ordinal counterexample using the optional Hw toolchain."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="a fresh directory")
parser.add_argument("--baseline", type=Path, default=Path("_build/hw-nov30/combined-fixed-0"))
parser.add_argument("--hw-source", type=Path, default=Path("_build/hw-nov30/work/roots/repository/rocq"))
args = parser.parse_args()
here = Path(__file__).resolve().parent
output = args.output.resolve()
output.mkdir(parents=True, exist_ok=False)
prior = output / "prior"
subprocess.run([sys.executable, here.parent / "UniformEmpty/replay.py", prior,
                "--baseline", args.baseline.resolve(), "--hw-source", args.hw_source.resolve()], check=True)
records = json.loads((prior / "stages.json").read_text())
cmd = records[-1]["command"]
loadpath = [part for index, flag in enumerate(cmd) if flag == "-Q" for part in cmd[index:index + 3]]
switch = Path(cmd[0]).parent.parent
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch / "lib"))
stages = []


def run(stage, argv):
    log = output / f"{stage}.log"
    start = datetime.now(timezone.utc).isoformat()
    with log.open("wb") as stream:
        process = subprocess.run(argv, cwd=output, env=env, stdout=stream, stderr=subprocess.STDOUT)
    stages.append(dict(stage=stage, argv=list(map(str, argv)), start=start,
                       end=datetime.now(timezone.utc).isoformat(), exit=process.returncode,
                       log_sha256=digest(log)))
    (output / "stages.json").write_text(json.dumps(stages, indent=2) + "\n")
    if process.returncode:
        raise SystemExit(f"{stage} failed\n{log.read_text()[-2500:]}")
    return log


# Add units missing from the prior snapshot into their existing namespace.
# No prior source or object is replaced.
units = {"Uniform": ["Validation"], "UniformTarget": ["Partial", "Successor"],
         "UniformLogic": ["CarrierTest", "StandardCapacity"],
         "HierarchyTest": ["Graphs", "Language", "Replay", "Names", "Arithmetic",
                           "CarrierLaw", "Standard", "Readback", "TermReadback", "Numerals", "Controls", "Positive", "Diagram"],
         "HierarchyTestAudit": ["Literal"]}
audit = here.parents[3] / "docs/direct-r-handoff/verification/step3-hierarchy-test"
for local in ("HierarchyTest", "HierarchyTestAudit"):
    (output / local).mkdir()
    loadpath.extend(["-Q", str(output / local), local])
sources = {}
objects = {}
reports = {}
for lib, names in units.items():
    folder = output / lib if (output / lib).is_dir() else prior / lib
    for name in names:
        source = (audit if lib == "HierarchyTestAudit" else here.parent / lib) / f"{name}.v"
        target = folder / source.name
        if target.exists():
            raise SystemExit(f"Duplicate compilation target {target}")
        shutil.copyfile(source, target)
        key = f"{lib}.{name}"
        log = run(key, [cmd[0], "compile", "-q", *loadpath, target])
        closed = log.read_text().splitlines().count("Closed under the global context")
        if closed != len(re.findall(r"^Print Assumptions ", source.read_text(), re.M)):
            raise SystemExit(f"Incomplete closed reports for {key}")
        reports[key] = closed
        sources[key] = digest(source)
        objects[key] = digest(target.with_suffix(".vo"))

kernel = run("kernel", [cmd[0], "check", "-o", "-bytecode-compiler", "yes", *loadpath,
                        "UniformTest.Hierarchy", *sources])
body = kernel.read_bytes()
checked = {s.decode() for s in re.findall(rb"^Checking library: ([\w.']+)\s*$", body, re.M)}
if set(sources).union({"UniformTest.Hierarchy"}) - checked or b"Modules were successfully checked" not in body:
    raise SystemExit("Recursive kernel coverage incomplete")
context = body[body.index(b"CONTEXT SUMMARY"):]
if context != (prior / "context.txt").read_bytes():
    raise SystemExit("Assumption context differs from pristine")
(output / "context.txt").write_bytes(context)
result = dict(version=json.loads((prior / "result.json").read_text())["version"],
              source_sha256=sources, object_sha256=objects, reports=reports,
              checked_libraries=sorted(checked), recursive=len(checked), kernel_sha256=digest(kernel),
              sources_total=len(sources), pristine_context_sha256=digest(output / "context.txt"),
              prior_result_sha256=digest(prior / "result.json"), stages_sha256=digest(output / "stages.json"))
(output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"{len(sources)} additional units, {len(checked)} libraries rechecked, {sum(reports.values())} closed reports")
