"""Compile the representative binder specimen against a completed HierarchyTest replay."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="fresh directory for sources, objects and logs")
parser.add_argument("--hierarchy", type=Path,
                    default=here.parents[3] / "_build/step3-hierarchy-run/verified",
                    help="completed output of HierarchyTest/replay.py")
args = parser.parse_args()
hierarchy = args.hierarchy.resolve()
stages_file = hierarchy / "stages.json"
result = json.loads((hierarchy / "result.json").read_text())
if digest(stages_file) != result["stages_sha256"]:
    parser.exit(1, f"Hierarchy stage record differs from {hierarchy}/result.json\n")
stages = json.loads(stages_file.read_text())
stage = next(s for s in stages if s["stage"] == "HierarchyTest.Replay")
if stage["exit"] != 0:
    parser.exit(1, "HierarchyTest.Replay did not compile in the supplied run\n")

# Preserve the verified -Q order, including both Hw roots and both Fragments roots.
compiler = stage["argv"][:-1]
switch = Path(compiler[0]).parent.parent
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch / "lib"))
version = subprocess.check_output([compiler[0], "--version"], env=env, text=True).strip()
if version != result["version"].strip():
    parser.exit(1, f"Compiler differs from the hierarchy run: {version}\n")

units = {
    "ProofLines": ("FormulaTable", "AxiomLookup", "Replay", "PinnedReplay"),
    "RepresentativeReplay": ("Frame", "Trace", "Specimen"),
}
output = args.output.resolve()
output.mkdir(parents=True, exist_ok=False)
for lib in units:
    (output / lib).mkdir()
    compiler.extend(["-Q", str(output / lib), lib])

receipt = dict(hierarchy=str(hierarchy), hierarchy_stages_sha256=digest(stages_file),
               version=version, compiler=compiler, stages=[])
for lib, names in units.items():
    for name in names:
        unit = f"{lib}.{name}"
        source = here.parent / lib / f"{name}.v"
        target = output / lib / source.name
        shutil.copyfile(source, target)
        log = output / f"{unit}.log"
        start = datetime.now(timezone.utc).isoformat()
        with log.open("wb") as stream:
            run = subprocess.run([*compiler, str(target)], cwd=output, env=env,
                                 stdout=stream, stderr=subprocess.STDOUT)
        record = dict(unit=unit, input=str(target), source_sha256=digest(target), start=start,
                      end=datetime.now(timezone.utc).isoformat(), exit=run.returncode,
                      log=log.name, log_sha256=digest(log))
        reports = log.read_text().splitlines().count("Closed under the global context")
        expected = sum(line.startswith("Print Assumptions ") for line in target.read_text().splitlines())
        record["closed_reports"] = reports
        if run.returncode == 0:
            record["object_sha256"] = digest(target.with_suffix(".vo"))
        receipt["stages"].append(record)
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        if run.returncode:
            parser.exit(run.returncode, f"{unit} failed; see {log}\n{log.read_text()[-2000:]}\n")
        if reports != expected:
            parser.exit(1, f"{unit} printed {reports} closed assumption reports; expected {expected}\n")
        print(f"{unit} OK ({reports} closed reports)", flush=True)
print(output / "receipt.json")
