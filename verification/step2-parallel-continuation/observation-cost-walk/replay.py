"""Fresh compilation and recursive kernel check of the observation cost endpoints."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil

here = Path(__file__).resolve().parent
repo = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
parser.add_argument("--graft", type=Path, default=None, help="Use the separately staged widened WalkCostGraft source")
args_cli = parser.parse_args()
work = args_cli.output.resolve()
work.mkdir(parents=True)
utils = runpy.run_path(str(repo/"tools/check-step2-handoff.py"))
save, digest = utils["write_json"], utils["digest"]
home = Path(os.getenv("DIRECT_R_LOCAL_HOME", Path.home()/".local/share/pts-rk-ci"))
switch = os.getenv("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
prefix = home/"opam"/switch
env = dict(os.environ, PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",
           OPAMROOT=str(home/"opam"), OPAMSWITCH=switch, OPAM_SWITCH_PREFIX=str(prefix),
           OCAMLPATH=str(prefix/"lib"), ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
checks = utils["Checks"](work, env)
versions = checks.run("versions", ["opam", "list", "--installed", "--color=never", "--columns=name,version",
                                  "--short", *utils["PINNED"]], repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in utils["PINNED"]) == utils["PINNED"]
rev = checks.run("revision", ["git", "rev-parse", "HEAD"], repo).read_text().strip()
base = repo/"theories"
step = base/"self_consistency/manuscript_step2"
sc, nc = "PTSrk.SelfConsistency", "PTSrk.NormalizationComplexity"
obs, cost, external, audit = "PTSrk.FiniteObservations", "ManuscriptObservationCost", "ObserverExpansion", "CostAudit"
paths = {"PTSrk": base, nc: base/"NormalizationComplexity", sc: base/"self_consistency",
         obs: step/"constant_separation", "ObserverSubstitution": step/"observer_substitution", cost: step/"observation_cost", external: step/"observer_expansion", "ManuscriptObserverWindow": step/"observer_window", "ManuscriptCostedExpansion": here, audit: here}
src, build = work/"src", work/"build"
src.mkdir()
(src/"dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
deps = []
for name in paths:
    (src/name).mkdir()
    (src/name/"dune").write_text(f"(rocq.theory (name {name}) (theories Stdlib Equations {' '.join(deps)}))\n")
    deps.append(name)
inputs = {}
todo = [(audit, "Probe"), ("PTSrk", "Ranks")]
while todo:
    name, unit = todo.pop()
    key = name+"."+unit
    if key in inputs:
        continue
    p = src/name/(unit+".v")
    original = args_cli.graft if key=="ObserverExpansion.WalkCostGraft" and args_cli.graft else paths[name]/p.name
    shutil.copyfile(original, p)
    inputs[key] = digest(p)
    source = p.read_text()
    for lib, names in re.findall(r"^From ([\w.]+) Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.", source, re.M):
        if lib in paths:
            todo.extend((lib, m) for m in names.replace("-(notations)", "").split())
    for names in re.findall(r"^Require\s+(?:(?:Import|Export)\s+)?([\w\s.]+?)\.(?=\s|$)", source, re.M):
        for mod in names.split():
            lib, _, m = mod.rpartition(".")
            lib = lib or name
            if lib in paths and (paths[lib]/(m+".v")).is_file():
                todo.append((lib, m))
save(work/"inputs.json", inputs)
assert {p.stem for p in paths[cost].glob("*.v")} == {p.stem for p in (src/cost).glob("*.v")}
reports = re.findall(r"^Print Assumptions ([\w.]+)\.", (here/"Probe.v").read_text(), re.M)
probe = src/audit/"Probe.v"
probe.write_text(re.sub(r"^Print Assumptions ([\w.]+)\.", lambda m:
    f'Goal True. idtac "BEGIN {m[1]}". Abort.\n{m[0]}\nGoal True. idtac "END {m[1]}". Abort.', probe.read_text(), flags=re.M))
log = checks.run("compile", ["dune", "build", "--root", src, "--build-dir", build, "--cache=disabled",
                            "--display=short", "--no-buffer", "-j", "4", audit+"/Probe.vo", "PTSrk/Ranks.vo"], src)
utils["coverage"](log, reports)
save(work/"objects.json", utils["source_map"](src, build))
tree = checks.run("upstream-tree", ["git", "ls-tree", "-r", utils["BASELINE"], "--", "theories"], repo)
blobs = {p:h for h,p in re.findall(r"blob (\w+)\t(.*)", tree.read_text())}
for p in (src/"PTSrk").glob("*.v"):
    raw = p.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\x00"+raw).hexdigest() == blobs["theories/"+p.name]
load = [field for name in paths for field in ("-Q", build/"default"/name, name)]
contexts, seen = [], {}
for label, root in [("pristine", "PTSrk.Ranks"), ("candidate", audit+".Probe")]:
    log = checks.run(label, ["rocq", "check", "-o", "-bytecode-compiler", "yes", *load, root], src)
    raw = log.read_text()
    libs = set(re.findall(r"^Checking library: (\S+)\s*$", raw, re.M))
    assert root in libs and "Modules were successfully checked" in raw
    if label == "candidate":
        assert set(inputs)-{"PTSrk.Ranks"} <= libs
    seen[label] = len(libs)
    contexts.append(raw[raw.index("CONTEXT SUMMARY"):])
assert contexts[0] == contexts[1]
for key, old in inputs.items():
    name, mod = key.rsplit(".", 1)
    original = args_cli.graft if key=="ObserverExpansion.WalkCostGraft" and args_cli.graft else paths[name]/(mod+".v")
    assert digest(original) == old
(work/"context.txt").write_text(contexts[0])
save(work/"receipt.json", dict(revision=rev, pristine=utils["BASELINE"], versions=utils["PINNED"], checked=seen,
                               closed=reports, identical_context=True, input_count=len(inputs),
                               inputs_sha256=digest(work/"inputs.json"), objects_sha256=digest(work/"objects.json")))
print((work/"receipt.json").read_text(),flush=True)
