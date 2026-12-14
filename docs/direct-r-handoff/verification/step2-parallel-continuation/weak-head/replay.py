#!/usr/bin/env python3
"""Run from the repository root with a new output directory."""
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

root = Path.cwd().resolve()
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=False)
source = root / "theories/self_consistency/manuscript_step2"
cache = Path(os.environ.get("PTSRK_DEV_BUILD_DIR", root / "_build/rocq-dev-step2-receiving")) / "default/theories"
switch = Path(os.environ.get("PTSRK_SWITCH", Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"))
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch / "lib"))
upstream = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
claims = {
    "TaggedSyntax": ["observed_constants", "product_fields", "sort_not_variable"],
    "ScopedEvaluation": ["substitute_judgment", "change_context", "preserve", "terminal"],
    "HereditaryEvaluation": ["hereditary_total", "normalize", "fresh_type_empty", "closed_bottom_empty"],
    "OriginalEndpoint": ["weak_head_reduct", "original_bottom"],
    "SpineGradesEA": ["application_edge", "no_application", "universal"],
    "SpineProjection": ["projected_history"],
}
modules = ["CheckedEquations", "TaggedSyntax", "ScopedEvaluation", "HereditaryEvaluation",
           "OriginalEndpoint", "SpineGradesEA", "SpineProjection"]
targets = ["ManuscriptWeakHead.OriginalEndpoint", "ManuscriptWeakHead.SpineProjection"]
if sys.argv[2:] == ["--degree-pass"]:
    added = {
        "ActiveLabels": ["selected_subject", "selected_typing", "marked_instantiate"],
        "DegreePass": ["pass_typed", "pass_descends", "rounds_normal"],
        "PassBounds": ["pass_trace", "rounds_trace", "count_bound"],
        "PassMachine": ["execute_correct", "pass_work", "run_correct", "rounds_work"],
        "RankedNormalization": ["forget_trace", "normalize_at", "normalize_judgment",
                                "original_elementary", "ExposedCallee.same_pass"],
    }
    modules.extend(added)
    claims.update(added)
    targets.append("ManuscriptWeakHead.RankedNormalization")
elif sys.argv[2:]:
    sys.exit("usage: replay.py NEW_OUTPUT_DIRECTORY [--degree-pass]")
log_dir = out / "logs"
log_dir.mkdir()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


receipt = {"started": now(), "host": platform.platform(), "upstream": upstream,
           "claims": claims, "sources": {}, "commands": []}


def save():
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


def run(label, command, cwd=root):
    argv = list(map(str, command))
    path = log_dir / f"{label}.log"
    started = now()
    with path.open("wb") as log:
        result = subprocess.run(argv, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
    receipt["commands"].append(dict(stage=label, cwd=str(cwd), argv=argv, start=started, end=now(),
                                    exit=result.returncode, log_sha256=digest(path)))
    save()
    print(label, result.returncode, flush=True)
    if result.returncode:
        sys.exit(path.read_text(errors="replace")[-2500:])
    return path.read_text()


run("head", ["git", "rev-parse", "HEAD"])
run("rocq", ["rocq", "--version"])
run("ocaml", ["ocamlc", "-version"])
run("dune", ["dune", "--version"])
inc = out / "observations"
ours = out / "weak_head"
inc.mkdir()
ours.mkdir()
roots = [(cache, "PTSrk"), (cache / "NormalizationComplexity", "PTSrk.NormalizationComplexity"),
         (cache / "Interpretation_of_R", "Interpretation_of_R"),
         (cache / "self_consistency", "PTSrk.SelfConsistency"),
         (inc, "PTSrk.FiniteObservations"), (ours, "ManuscriptWeakHead")]
load = [a for path, library in roots for a in ("-Q", path, library)]
for src_dir, dst_dir, names in [(source / "constant_separation", inc, ["FiniteObservations", "CheckedEquality"]),
                                (source / "weak_head", ours, modules)]:
    for name in names:
        src = src_dir / f"{name}.v"
        dst = dst_dir / src.name
        shutil.copyfile(src, dst)
        receipt["sources"][str(src.relative_to(root))] = digest(dst)
        run(name, ["rocq", "compile", "-q", *load, dst], dst_dir)
receipt["sources"][str((source / "weak_head/dune").relative_to(root))] = digest(source / "weak_head/dune")

audit = out / "Audit.v"
audit.write_text("Require " + " ".join(targets) + ".\n" + "".join(
    f"Check ManuscriptWeakHead.{module}.{name}.\nPrint Assumptions ManuscriptWeakHead.{module}.{name}.\n"
    for module in claims for name in claims[module]))
audit_log = run("assumptions", ["rocq", "compile", "-q", *load, audit], out)
receipt["closed_reports"] = audit_log.count("Closed under the global context")
assert receipt["closed_reports"] == sum(map(len, claims.values()))
kernel = ["rocq", "check", "-o", "-bytecode-compiler", "yes"]
checked = run("kernel", kernel + load + targets, out)
libraries = re.findall(r"^Checking library: (.+)$", checked, flags=re.M)
assert all("ManuscriptWeakHead." + name in libraries for name in modules)
assert "PTSrk.FiniteObservations.CheckedEquality" in libraries
assert "Modules were successfully checked" in checked
receipt["libraries_checked"] = len(libraries)
receipt["objects"] = {f"{d.name}/{p.name}": digest(p) for d in [inc, ours] for p in sorted(d.glob("*.vo"))}

pristine = out / "pristine"
pristine.mkdir()
run("pristine-export", ["git", "archive", "-o", out / "upstream.tar", upstream, "theories", "dune-project"])
run("pristine-extract", ["tar", "-xf", out / "upstream.tar", "-C", pristine])
run("pristine-build", ["dune", "build", "--root", pristine, "--cache=disabled", "theories/Ranks.vo"], pristine)
baseline = run("pristine-kernel", kernel + ["-Q", pristine / "_build/default/theories", "PTSrk", "PTSrk.Ranks"], pristine)
assert "Modules were successfully checked" in baseline
context = checked.split("CONTEXT SUMMARY", 1)[1].strip()
assert context == baseline.split("CONTEXT SUMMARY", 1)[1].strip()
receipt.update(pristine_context_matches=True, context=context, ended=now())
for name in ["kernel", "pristine-kernel"]:
    src = log_dir / f"{name}.log"
    (log_dir / f"{name}.log.gz").write_bytes(gzip.compress(src.read_bytes(), mtime=0))
save()
print(f"{len(libraries)} libraries, {receipt['closed_reports']} closed assumptions reports, pristine match", flush=True)
