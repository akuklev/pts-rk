"""Fresh, local Dune project containing the source closure of the proof roots."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import zipfile
import subprocess
import sys
from datetime import datetime, timezone

here = Path(__file__).resolve().parent
repo = here.parents[4]
p = argparse.ArgumentParser()
p.add_argument("scratch", type=Path)
p.add_argument("--dev", action="store_true", help="reuse scratch for incremental checks")
p.add_argument("--guard-only", action="store_true", help="select the five roots in the guard acceptance")
args = p.parse_args()
scratch = args.scratch.resolve()
scratch.mkdir(parents=True, exist_ok=args.dev)
roots = {
    "Bridge": here,
    "PTSHw": repo / "theories/self_consistency/hw_transfer",
    "Hw": repo / "_build/hw-nov30/work/roots/repository/rocq",
    "PTSrk": repo / "theories",
    "PTSrk.NormalizationComplexity": repo / "theories/NormalizationComplexity",
    "PTSrk.SelfConsistency": repo / "theories/self_consistency",
    "PTSrk.Combinatory": repo / "theories/CombinatoryLogic-rk",
    "Interpretation_of_R": repo / "theories/Interpretation_of_R",
}
vendor = repo / "_build/hw-nov30/work/roots/repository/third_party"
roots.update(FOL=vendor/"fol/theories", Undecidability=vendor/"undecidability/theories")
switch = Path(os.getenv("DIRECT_R_LOCAL_HOME", Path.home()/".local/share/pts-rk-ci")) / "opam" / os.getenv("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
env = dict(os.environ, PATH=str(switch/"bin")+":"+os.environ["PATH"], OCAMLPATH=str(switch/"lib"),
           OPAM_SWITCH_PREFIX=str(switch), ROCQLIB=str(switch/"lib/coq"), ROCQRUNTIMELIB=str(switch/"lib/rocq-runtime"))
def digest(data):
    return hashlib.sha256(data).hexdigest()

sources = {}
compiled_sources = {}
if not args.dev:
    with zipfile.ZipFile(repo/"_build/hw-nov30/hw.zip") as bundle:
        index = {row["path"]: row["sha256"] for row in map(json.loads, bundle.open("index/files.jsonl"))
                 if row["path"].startswith(("roots/repository/rocq/", "roots/repository/third_party/"))}
relations = {}
guard_roots = ("EncodedGuard", "GuardRecode", "HilbertGuard", "ProjectToHw", "TowerComparison")
targets = [here / (name + ".v") for name in guard_roots] if args.guard_only else sorted(here.glob("*.v"))
def stage(ns, module):
    name = ns + "." + module
    if name in sources:
        return
    src = roots[ns] / (module.replace(".", "/") + ".v")
    data = src.read_bytes()
    sources[name] = hashlib.sha256(data).hexdigest()
    if name == "Undecidability.Shared.Libs.PSL.Prelim":
        assert sources[name] == "a7c329bddb0e742c0ad3cccb6d3986b88c278bd9bdb51d76eff374f9f785cf90"
        data = data.replace(b"FinFun.Injective", b"Finite.Injective").replace(b"FinFun.Surjective", b"Finite.Surjective")
    if not args.dev and ns in ("Hw", "FOL", "Undecidability"):
        restored = repo / "_build/hw-nov30/work/roots/repository"
        assert sources[name] == index["roots/repository/"+str(src.relative_to(restored))], name
    compiled_sources[name] = digest(data)
    dst = scratch / ns / (module.replace(".", "/") + ".v")
    dst.parent.mkdir(parents=True, exist_ok=True)
    if not dst.exists() or dst.read_bytes() != data:
        dst.write_bytes(data)
    used = relations.setdefault(ns, set())
    # Dune/rocq dep independently resolve the projected library imports.
    s = re.sub(r"\(\*.*?\*\)", "", data.decode(), flags=re.S)
    for m in re.finditer(r"(?:From\s+([\w.]+)\s+)?Require\s+(?:(?:Import|Export)\s+)?(?:-\(notations\)\s+)?([\w.\s]+?)\.(?=\s|$)", s):
        for item in m[2].split():
            full = ".".join(filter(None, (m[1], item)))
            lib, _, sub = full.rpartition(".")
            if full.startswith(("FOL.", "Undecidability.")):
                lib, sub = full.split(".", 1)
                if lib != ns:
                    used.add(lib)
                continue
            if lib.startswith("Hw."):
                lib, sub = "Hw", full[3:]
            if not lib and (roots[ns] / (sub+".v")).is_file():
                lib = ns
            if lib not in roots:
                continue
            if lib != ns:
                used.add(lib)
            stage(lib, sub)
for t in targets:
    stage("Bridge", t.stem)
for lib in ("Undecidability", "FOL"):
    for src in sorted(roots[lib].rglob("*.v")):
        stage(lib, ".".join(src.relative_to(roots[lib]).with_suffix("").parts))
for ns, deps in relations.items():
    (scratch/ns/"dune").write_text(("(include_subdirs qualified)\n" if ns in ("Hw", "FOL", "Undecidability") else "")+"(rocq.theory (name "+ns+") (theories Stdlib Ltac2 Equations "+" ".join(sorted(deps))+"))\n")
(scratch/"dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
(scratch/"inputs.json").write_text(json.dumps(sources, sort_keys=True, indent=2)+"\n")
(scratch/"compiled-inputs.json").write_text(json.dumps(compiled_sources, sort_keys=True, indent=2)+"\n")
def run(name, cmd, cwd=scratch):
    start = datetime.now(timezone.utc).isoformat()
    with (scratch/(name+".log")).open("w") as out:
        result = subprocess.run(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    item = dict(stage=name, command=cmd, start=start, end=datetime.now(timezone.utc).isoformat(), exit=result.returncode, cwd=str(cwd), log_sha256=digest((scratch/(name+".log")).read_bytes()))
    with (scratch/"runs.jsonl").open("a") as f:
        print(json.dumps(item), file=f)
    print(name, result.returncode, flush=True)
    if result.returncode:
        print((scratch/(name+".log")).read_text()[-4000:])
        sys.exit(result.returncode)
run("version", ["rocq", "--version"])
run("ocaml-version", ["ocamlc", "-version"])
run("dune-version", ["dune", "--version"])
run("build", ["dune", "build", "--root", str(scratch), "--display=short", "--no-buffer", "--cache=disabled", "-j", "6",
              *["Bridge/"+t.stem+".vo" for t in targets]])
if not args.dev:
    load = [arg for ns in relations for arg in ("-Q", str(scratch/"_build/default"/ns), ns)]
    build = scratch/"_build/default"
    root_names = ["Bridge."+t.stem for t in targets]
    reports = [line for t in targets for line in t.read_text().splitlines()
               if line.startswith("Print Assumptions ")]
    audit = scratch/"Audit.v"
    audit.write_text("From Bridge Require Import "+" ".join(t.stem for t in targets)+".\n"+
                     "\n".join(reports)+"\n")
    run("assumptions", ["rocq", "compile", "-q", *load, str(audit)])
    assert (scratch/"assumptions.log").read_text().splitlines() == ["Closed under the global context"]*len(reports)
    run("kernel", ["rocq", "check", "-bytecode-compiler", "yes", "-o", *load, *root_names])
    pristine = scratch/"pristine"
    pristine.mkdir()
    rev = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
    run("pristine-export", ["git","archive","--format=tar","-o",str(scratch/"pristine.tar"),
                            rev,"dune-project","theories"], repo)
    run("pristine-extract", ["tar","-xf",str(scratch/"pristine.tar"),"-C",str(pristine)])
    run("pristine-build", ["dune","build","--root",str(pristine),"--cache=disabled",
                           "--no-buffer","theories/Ranks.vo"], pristine)
    run("pristine-kernel", ["rocq","check","-o","-bytecode-compiler","yes","-Q",
                            str(pristine/"_build/default/theories"),"PTSrk","PTSrk.Ranks"], pristine)
    log = (scratch/"kernel.log").read_text()
    footer = lambda s: s.split("CONTEXT SUMMARY", 1)[1].strip()
    actual, upstream = footer(log), footer((scratch/"pristine-kernel.log").read_text())
    objects = {name for name in re.findall(r"^Checking library: (.+)$", log, re.M)}
    assert set(root_names) <= objects and "Modules were successfully checked" in log
    summary = dict(roots=root_names, assumptions=reports, closed_reports=len(reports),
                   libraries_checked=len(objects), pristine_revision=rev, context_matches=actual==upstream,
                   kernel_context=actual, pristine_context=upstream)
    summary["object_hashes"] = {str(f.relative_to(build)):digest(f.read_bytes()) for f in build.rglob("*.vo")}
    (scratch/"acceptance.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("recursive kernel libraries", len(objects), "context matches pristine", actual == upstream)
    if actual != upstream:
        sys.exit("Kernel context differs from the pristine context")
