"""Replay the accepted Step 3 snapshot on the repository's pinned Rocq switch."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path, help="new directory for replay files and logs")
choice = parser.add_mutually_exclusive_group(required=True)
choice.add_argument("--frozen", type=Path, help="accepted, namespace-mapped .v/.vo directory")
choice.add_argument("--rebuild", action="store_true", help="recompile the archived source closure")
choice.add_argument("--sources", action="store_true", help="extract and verify just the source closure")
args = parser.parse_args()
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
receipt = json.loads((base / "receipt.json").read_bytes())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def validate(condition, message):
    if not condition:
        raise ValueError(message)

archive = base / "evidence.tar.gz"
validate(digest(archive) == receipt["evidence_archive"]["sha256"], "evidence archive hash")
with tarfile.open(archive) as evidence:
    coverage_bytes = evidence.extractfile("coverage.json").read()
    validate(hashlib.sha256(coverage_bytes).hexdigest() == receipt["coverage_sha256"], "coverage hash")
    coverage = json.loads(coverage_bytes)
    order = json.load(evidence.extractfile("checks/snapshot-order.json"))
    reports = evidence.extractfile("all-assumptions.v").read()
    expected_context = evidence.extractfile("candidate-context.txt").read()
project = {}
for name, record in coverage.items():
    if "source" in record:
        namespace, unit = name.rsplit(".", 1)
        project[f"{namespace}/{unit}.v"] = record
validate(len(order) == len(set(order)) and set(order) == set(project), "source build order")
tree = args.frozen.resolve() if args.frozen else work / "lib"
if not args.frozen:
    source_archive = base / "full-sources.tar.gz"
    validate(digest(source_archive) == receipt["full_sources"]["sha256"], "source archive hash")
    with tarfile.open(source_archive) as source:
        for member in source:
            validate(member.isfile() and member.name in project, member.name)
            path = tree / member.name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                output.write(source.extractfile(member).read())
for name, record in project.items():
    validate(digest(tree / name) == record["source"], name)
    if args.frozen:
        validate(digest((tree / name).with_suffix(".vo")) == record["object"], name + " object")
print("Verified", len(project), "project sources", flush=True)
if args.sources:
    print("Dependency order and all project sources match the receipt.")
    raise SystemExit(0)

flags = []
for namespace in sorted({p.split("/")[0] for p in project}):
    flags.extend(["-Q", str(tree / namespace), namespace])
def rocq(command, options, output):
    with (work / output).open("wb") as stream:
        subprocess.run(["rocq", command, *flags, *options], cwd=work, stdout=stream,
                       stderr=subprocess.STDOUT, check=True)

if args.rebuild:
    logs = work / "compile"
    logs.mkdir()
    for source in order:
        rocq("compile", ["-q", str(tree / source)], "compile/" + source.replace("/", ".") + ".log")
    inputs = [*receipt["roots"], "Corelib.ssr.ssrunder", "Stdlib.Arith.PeanoNat"]
else:
    inputs = []
    for name in sorted(coverage):
        if coverage[name]["verification"] == "direct":
            inputs.extend(["-norec", name])
rocq("check", ["-o", "-bytecode-compiler", "yes", *inputs], "kernel.log")
log = (work / "kernel.log").read_bytes()
validate(b"Modules were successfully checked" in log, "kernel success")
validate(log[log.index(b"CONTEXT SUMMARY"):] == expected_context, "kernel context")
installed = {}
for raw in re.findall(rb"^\[intern (.+?\.vo) \.\.\.", log, re.M):
    path = Path(raw.decode())
    for marker, prefix in [("/lib/coq/theories/", "Corelib."), ("/lib/coq/user-contrib/", "")]:
        if marker in str(path) and not path.is_relative_to(tree):
            name = prefix + str(path).split(marker, 1)[1][:-3].replace("/", ".")
            installed[name] = digest(path)
            break
expected = {n: row["object"] for n, row in coverage.items() if "source" not in row}
validate(installed == expected, "switch library coverage or object digest")
(work / "reports.v").write_bytes(reports)
rocq("repl", ["-q", "-batch", "-l", str(work / "reports.v")], "reports.log")
report_text = (work / "reports.log").read_text()
matches = re.findall(r"^BEGIN (\S+)\s*\n(.*?)^END (\S+)\s*$", report_text, re.M | re.S)
validate(len(matches) == receipt["reports_total"] and
         all(l == r and body.strip() == "Closed under the global context" for l, body, r in matches),
         "assumption reports")
print("Kernel context matched. Verified", len(matches), "closed reports.", flush=True)
