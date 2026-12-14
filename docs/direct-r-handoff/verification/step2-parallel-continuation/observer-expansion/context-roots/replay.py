"""Extend a source-only, cache-disabled priced inverse build and recheck the whole root closure."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[5]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="new directory for root evidence")
parser.add_argument("--base", type=Path, help="verified priced-walk replay. This extends its src/build in place.")
args = parser.parse_args()
work = args.output.resolve()
work.mkdir(parents=True)
base = args.base.resolve() if args.base else work/"priced-base"
if args.base is None:
    subprocess.run([sys.executable, here.parent/"priced-walk/replay.py", base], check=True)
src, build = base/"src", base/"build"
utils = runpy.run_path(str(repo/"tools/check-step2-handoff.py"))
digest, save = utils["digest"], utils["write_json"]
receipt = json.loads((base/"result.json").read_text())
assert receipt["status"] == "passed" and receipt["identical_context"]
inherited = json.loads((base/"inputs.json").read_text())
assert digest(base/"inputs.json") == receipt["input_sha256"]
compiled = json.loads((base/"objects.json").read_text())
for name, obj in compiled.items():
    assert digest(src/name) == obj["source_sha256"]
    assert digest((build/"default"/name).with_suffix(".vo")) == obj["object_sha256"]
home = Path(os.getenv("DIRECT_R_LOCAL_HOME", Path.home()/".local/share/pts-rk-ci"))
switch = os.getenv("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
prefix = home/"opam"/switch
env = dict(os.environ, PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}", OPAMROOT=str(home/"opam"),
           OPAMSWITCH=switch, OPAM_SWITCH_PREFIX=str(prefix), OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"))
checks = utils["Checks"](work, env)
versions = checks.run("versions",["opam","list","--installed","--color=never","--columns=name,version",
                                   "--short",*utils["PINNED"]],repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in utils["PINNED"]) == utils["PINNED"]
assert checks.run("revision",["git","rev-parse","HEAD"],repo).read_text().strip() == receipt["revision"]
theories = repo/"theories"
paths = {"PTSrk":theories,"PTSrk.NormalizationComplexity":theories/"NormalizationComplexity",
         "PTSrk.SelfConsistency":theories/"self_consistency"}
for dune in (theories/"self_consistency/manuscript_step2").rglob("dune"):
    match = re.search(r"\(rocq\.theory\s+\(name ([\w.]+)\)",dune.read_text())
    if match:
        paths[match[1]] = dune.parent
root = "ObserverExpansionRoots"
seeds = ["Roots","RootTables","RootGrafts","RootReceive"]
walk = "ObserverContextWalk"
audit = "RootCallbackAudit"
todo = [(root, m) for m in seeds] + [(walk, "Checked")]
inputs, direct = {}, {}
while todo:
    ns, name = todo.pop()
    key = ns+"."+name
    if key in inputs:
        continue
    original = paths[ns]/(name+".v")
    p = src/ns/original.name
    p.parent.mkdir(exist_ok=True)
    inputs[key] = digest(original)
    if p.exists():
        assert digest(p) == inputs[key], key
    else:
        shutil.copyfile(original,p)
    deps = direct.setdefault(ns,set())
    for lib, names in re.findall(r"^From ([\w.]+) Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.",p.read_text(),re.M):
        if lib in paths:
            todo.extend((lib,m) for m in names.replace("-(notations)","").split())
            if lib != ns:
                deps.add(lib)
    for names in re.findall(r"^Require\s+(?:(?:Import|Export)\s+)?([\w\s.]+?)\.(?=\s|$)",p.read_text(),re.M):
        for spec in names.split():
            lib,_,m = spec.rpartition(".")
            lib = lib or ns
            if lib in paths and (paths[lib]/(m+".v")).is_file():
                todo.append((lib,m))
                if lib != ns:
                    deps.add(lib)
for ns, deps in direct.items():
    dune = src/ns/"dune"
    if not dune.exists():
        dune.write_text(f"(rocq.theory (name {ns}) (theories Stdlib Equations {' '.join(sorted(deps))}))\n")
assert {k.split(".")[-1] for k in inputs if k.startswith(root+".")} == set(seeds)
reports = ["Roots.both","RootTables.inverse","RootTables.forward","RootTables.receive","RootReceive.copy",
           "RootReceive.rebase","RootReceive.square","RootReceive.linear","RootGrafts.inverse","RootGrafts.forward",
           "PricedEndpoint.construct","PricedEndpoint.universal","ObserverForwardCost.Endpoint.construct","AcceptedWindow.copy",
           "Checked.roots","Checked.transform","Checked.contextual_action"]
lines = [f"From {root} Require {' '.join(seeds)}.",f"From {walk} Require Checked.","From ObserverExpansionPriced Require PricedEndpoint.",
         "From ObserverForwardCost Require Endpoint.","From ManuscriptObserverWindow Require AcceptedWindow."]
lines += ["Set Printing Width 120.", "Check PricedEndpoint.construct.", "Check Roots.both.",
          "Check Checked.roots.", "Check Checked.transform.", "Check Checked.contextual_action."]
for name in reports:
    lines += [f'Goal True. idtac "BEGIN {name}". Abort.',f"Print Assumptions {name}.",f'Goal True. idtac "END {name}". Abort.']
(src/audit).mkdir()
(src/audit/"dune").write_text(f"(rocq.theory (name {audit}) (theories Stdlib Equations {root} {walk} ObserverForwardCost ObserverExpansionPriced ManuscriptObserverWindow))\n")
(src/audit/"Audit.v").write_text("\n".join(lines)+"\n")
save(work/"inputs.json",inputs)
log = checks.run("compile",["dune","build","--root",src,"--build-dir",build,"--cache=disabled",
                            "--display=short","--no-buffer","-j","4",audit+"/Audit.vo"],src)
utils["coverage"](log,reports)
objects = utils["source_map"](src,build)
save(work/"objects.json",objects)
load = [arg for ns in paths if (src/ns/"dune").exists() for arg in ("-Q",build/"default"/ns,ns)]
load += ["-Q",build/"default"/audit,audit]
tree = checks.run("pristine-tree",["git","ls-tree","-r",utils["BASELINE"],"--","theories"],repo)
blobs = {p:h for h,p in re.findall(r"blob (\w+)\t(.*)",tree.read_text())}
for p in (src/"PTSrk").glob("*.v"):
    raw = p.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == blobs["theories/"+p.name]
seen, contexts = {}, []
for label, endpoint in [("pristine","PTSrk.Ranks"),("candidate",audit+".Audit")]:
    data = checks.run(label,["rocq","check","-o","-bytecode-compiler","yes",*load,endpoint],src).read_text()
    libs = set(re.findall(r"^Checking library: (\S+)\s*$",data,re.M))
    assert endpoint in libs and "Modules were successfully checked" in data
    if label == "candidate":
        assert set(inputs) <= libs
    seen[label] = len(libs)
    contexts.append(data[data.index("CONTEXT SUMMARY"):])
assert contexts[0] == contexts[1] == (base/"context.txt").read_text()
unsafe = re.compile(r"\b(?:Admitted|admit|Axioms?|Parameters?|Conjecture)\b|Unset (?:Guard|Universe) Checking")
for mod in seeds:
    assert not unsafe.search((src/root/(mod+".v")).read_text())
for key, expected in inputs.items():
    ns,mod = key.rsplit(".",1)
    assert digest(paths[ns]/(mod+".v")) == expected
    assert objects[ns+"/"+mod+".v"]["source_sha256"] == expected
(work/"context.txt").write_text(contexts[0])
shutil.copyfile(src/audit/"Audit.v",work/"Audit.v")
save(work/"result.json",dict(status="passed",revision=receipt["revision"],pristine=utils["BASELINE"],
     versions=utils["PINNED"],reports=reports,checked=seen,identical_context=True,input_sha256=digest(work/"inputs.json"),
     parent_receipt_sha256=digest(base/"result.json"),source_count=len(inputs),inherited_source_count=len(set(inherited)&set(inputs)),
     registration_sha256=digest(paths[root]/"dune"),objects={m:str(build/"default"/root/(m+".vo")) for m in seeds}))
