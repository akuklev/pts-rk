"""Recompile the rank tests and two-coordinate replay, then check their full closure."""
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
parser.add_argument("--hierarchy", required=True, type=Path,
                    help="completed output of HierarchyTest/replay.py")
args = parser.parse_args()
out = args.output.resolve()
prior = args.hierarchy.resolve()
src = Path(__file__).resolve().parent.parent
probe = src.parents[2] / "docs/direct-r-handoff/verification/step3-witness-and-hull"
out.mkdir(parents=True, exist_ok=False)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def now():
    return datetime.now(timezone.utc).isoformat()

prior_cmd = json.loads((prior / "stages.json").read_text())[-1]["argv"]
rocq = Path(prior_cmd[0])
env = dict(os.environ, PATH=f"{rocq.parent}:{os.environ['PATH']}",
           OCAMLPATH=str(rocq.parent.parent / "lib"))
units = {
    "ProofLines": ["FormulaTable", "AxiomLookup", "Replay", "PinnedReplay"],
    "RankWitness": ["Cone", "Stopped", "Continuing", "StandardBits", "StandardMember", "StandardA"],
    "RankCountermodel": ["Split", "Cofinal", "Levels", "Cutoff", "Geometry", "Failure", "Site",
                         "Eventual", "Certificate", "Instance", "Endpoint"],
    "RepresentativeReplay": ["Frame", "Trace", "Specimen"],
    "WitnessAudit": ["Literal"],
}
flags = [part for i, flag in enumerate(prior_cmd) if flag == "-Q" and prior_cmd[i+2] not in units
         for part in prior_cmd[i:i+3]]
for lib in units:
    flags.extend(["-Q", str(out / lib), lib])
    (out / lib).mkdir()
records = []

def run(name, args):
    log = out / (name + ".log")
    command = [str(rocq), *args]
    start = now()
    with log.open("wb") as stream:
        result = subprocess.run(command, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
    records.append(dict(name=name, argv=command, start=start, end=now(), exit=result.returncode,
                        log_sha256=digest(log)))
    (out / "stages.json").write_text(json.dumps(records, indent=2) + "\n")
    if result.returncode:
        raise SystemExit(f"{name} failed: {log.read_text()[-1600:]}")
    return log

run("version", ["--version"])
sources, objects, reports = {}, {}, {}
for lib, names in units.items():
    for name in names:
        key = lib + "." + name
        source = (probe if lib == "WitnessAudit" else src / lib) / (name + ".v")
        copied = out / lib / source.name
        shutil.copyfile(source, copied)
        log = run(key, ["compile", "-q", *flags, str(copied)])
        reports[key] = log.read_text().splitlines().count("Closed under the global context")
        if reports[key] != len(re.findall(r"^Print Assumptions ", copied.read_text(), re.M)):
            raise SystemExit(f"Assumption report mismatch for {key}")
        sources[key] = digest(copied)
        objects[key] = digest(copied.with_suffix(".vo"))
anchors = ["Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder"]
kernel = run("kernel", ["check", "-o", "-bytecode-compiler", "yes", *flags, *anchors, *sources])
body = kernel.read_bytes()
checked = sorted(set(re.findall(r"^Checking library: ([\w.']+)\s*$", body.decode(), re.M)))
if set(sources).difference(checked) or b"Modules were successfully checked" not in body:
    raise SystemExit("Recursive kernel check incomplete")
context = body[body.index(b"CONTEXT SUMMARY"):]
if context != (prior / "context.txt").read_bytes():
    raise SystemExit("Assumption context changed")
(out / "context.txt").write_bytes(context)
result = dict(checked_libraries=checked, recursive=len(checked), source_sha256=sources,
              object_sha256=objects, reports=reports, stages_sha256=digest(out / "stages.json"),
              context_sha256=digest(out / "context.txt"), prior_sha256=digest(prior / "result.json"))
(out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"{len(sources)} units, {sum(reports.values())} closed reports, {len(checked)} libraries checked")
