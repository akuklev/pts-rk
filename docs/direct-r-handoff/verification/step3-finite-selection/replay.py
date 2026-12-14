"""Fresh compilation and recursive kernel check of a frozen optional Hw client."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile

from intake import HERE, HW, REPO, HIERARCHY, WITNESS, preflight, sha, verify

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("freeze", type=Path, help="JSON with units (Library.Unit -> source SHA-256)")
parser.add_argument("pristine", type=Path, help="fresh pristine.py output")
parser.add_argument("output", type=Path, help="new directory")
parser.add_argument("probes", nargs="+", type=Path, help="independent typed .v ascriptions")
args = parser.parse_args()
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=False)
pristine = args.pristine.resolve()
now = lambda: datetime.now(timezone.utc).isoformat()


def write(name, obj):
    (out / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


write("intake.json", preflight(pristine))
freeze = json.loads(args.freeze.read_bytes())
shutil.copyfile(args.freeze, out / "freeze.json")
for file, digest in freeze.get("registrations", {}).items():
    verify(REPO / file, digest)
paths = {}
origin = {}
units = freeze["units"]
if not units:
    raise ValueError("Empty optional client")
for key, digest in units.items():
    if not re.fullmatch(r"[A-Za-z]\w*\.[A-Za-z]\w*", key):
        raise ValueError(key)
    lib, unit = key.split(".")
    source = HW / lib / (unit + ".v")
    verify(source, digest)
    paths[key] = out / lib / source.name
    origin[key] = source
for source in args.probes:
    key = "SelectionAudit." + source.stem
    if key in paths:
        raise ValueError(f"Duplicate probe: {key}")
    paths[key] = out / "SelectionAudit" / source.name
    origin[key] = source.resolve()
for key, dest in paths.items():
    dest.parent.mkdir(exist_ok=True)
    shutil.copyfile(origin[key], dest)
    verify(dest, units.get(key, sha(origin[key])))

prior = REPO / "_build/step3-hierarchy-run/verified"
prior_command = json.loads((prior / "stages.json").read_bytes())[-1]["argv"]
rocq = Path(prior_command[0])
flags = [part for i, token in enumerate(prior_command) if token == "-Q"
         for part in prior_command[i:i + 3]]
# Preserve the order and the multiple Hw overlays in the accepted maps.
for extra in ("RankWitness", "RankCountermodel", "RepresentativeReplay"):
    flags += ["-Q", str(REPO / "_build/step3-witness-dec3/verify2" / extra), extra]
for lib in sorted({key.split(".")[0] for key in paths}):
    flags += ["-Q", str(out / lib), lib]
env = dict(os.environ, PATH=f"{rocq.parent}:{os.environ['PATH']}", OCAMLPATH=str(rocq.parent.parent / "lib"))
stages = []


def run(label, argv):
    log = out / (label + ".log")
    start = now()
    with log.open("wb") as stream:
        r = subprocess.run(argv, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
    stages.append(dict(stage=label, argv=list(map(str, argv)), start=start, end=now(),
                       exit=r.returncode, log_sha256=sha(log)))
    write("stages.json", stages)
    if r.returncode:
        sys.exit(f"{label} exited {r.returncode}. {log}\n{log.read_text()[-1200:]}")
    return log


run("version", [rocq, "--version"])
order = run("order", [rocq, "dep", "-sort", *flags, *paths.values()])
order_lines = order.read_text().splitlines()
# rocq dep also prints inherited source dependencies, in the same list.
targets = set(paths.values())
ordered = [Path(tok) for line in order_lines for tok in line.split()
           if tok.endswith(".v") and Path(tok) in targets]
if set(ordered) != set(paths.values()) or len(ordered) != len(paths):
    raise ValueError(f"Dependency sort incomplete: {order}")
logical = {v: k for k, v in paths.items()}
reports = {}
for src in ordered:
    key = logical[src]
    log = run(key, [rocq, "compile", "-q", *flags, src])
    count = log.read_text().splitlines().count("Closed under the global context")
    wanted = len(re.findall(r"^\s*Print Assumptions\s", src.read_text(), re.M))
    if wanted != count or (key.startswith("SelectionAudit.") and not count):
        raise ValueError(f"{key}: {count} closed vs {wanted} requested")
    reports[key] = count
anchors = ["Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder"]
kernel = run("kernel", [rocq, "check", "-o", "-bytecode-compiler", "yes", *flags, *anchors, *paths])
raw = kernel.read_bytes()
checked = sorted(set(re.findall(r"^Checking library: ([\w.']+)\s*$", raw.decode(), re.M)))
loaded = set(Path(os.fsdecode(p)).resolve() for p in re.findall(rb"^\[intern (.+?\.vo) \.\.\.", raw, re.M))
if (set(paths) - set(checked) or {v.with_suffix(".vo") for v in paths.values()} - loaded
        or len(checked) != len(loaded) or raw.count(b"Modules were successfully checked") != 1):
    raise ValueError("Recursive kernel coverage incomplete")
if raw.count(b"CONTEXT SUMMARY") != 1:
    raise ValueError("Kernel inventory missing")
context = raw[raw.index(b"CONTEXT SUMMARY"):]
if context != (pristine / "pristine-context.txt").read_bytes():
    raise ValueError("Candidate/pristine kernel summaries differ")
(out / "context.txt").write_bytes(context)
for k, p in paths.items():
    verify(origin[k], sha(p))
    if k in units:
        verify(p, units[k])
for file, digest in freeze.get("registrations", {}).items():
    verify(REPO / file, digest)
closure = {str(p): sha(p) for p in sorted(loaded)}
write("closure.json", closure)
history = {}
for package, member, receipt in (
    ("step3-hierarchy-test", "final/closure-sha256.json", HIERARCHY),
    ("step3-witness-and-hull", "arithmetic/objects.json", WITNESS),
):
    with tarfile.open(HERE.parent/package/"evidence.tar.gz") as t:
        for path, digest in json.load(t.extractfile(member)).items():
            history.setdefault(digest, []).append(dict(path=path, receipt_sha256=receipt))
coverage = {p: dict(sha256=digest, previous=history.get(digest, []),
                    fresh_focus=Path(p).is_relative_to(out), directly_checked=True)
            for p, digest in closure.items()}
write("coverage.json", coverage)
write("result.json", dict(checked=checked, direct=len(checked), modules=len(units),
      independent_probes=len(paths) - len(units), closed=reports,
      fresh_sources={k: sha(p) for k, p in paths.items()},
      fresh_objects={k: sha(p.with_suffix(".vo")) for k, p in paths.items()},
      stages_sha256=sha(out / "stages.json"), kernel_sha256=sha(kernel),
      context_sha256=sha(out / "context.txt"), closure_sha256=sha(out / "closure.json"),
      coverage_sha256=sha(out / "coverage.json"),
      exact_prior_matches=sum(bool(rec["previous"]) for rec in coverage.values())))
print(f"{len(units)} client units, {len(paths)-len(units)} probes, {sum(reports.values())} closed reports, {len(loaded)} recursive libraries")
