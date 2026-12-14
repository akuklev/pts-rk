#!/usr/bin/env python3
"""Recompile the preservation strand, recursively check it and compare pristine."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("out", type=Path)
stages = parser.add_mutually_exclusive_group()
stages.add_argument("--labels", action="store_true", help="check pairing with the physical six-rule certificate")
stages.add_argument("--substitution", action="store_true", help="check the binder and erased-step modules")
args = parser.parse_args()
root = Path.cwd()
src = Path(__file__).resolve().parent
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
logs = out / "logs"
logs.mkdir()
cache = Path(os.environ.get("PTSRK_DEV_BUILD_DIR", root / "_build/rocq-dev-step2-receiving")) / "default/theories"
switch = Path(os.environ.get("PTSRK_SWITCH", Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"))
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch / "lib"))
upstream = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
claims = {
    "Firing": ["fired"], "Frozen": ["outputs", "preserve", "uniform"],
    "VariableContext": ["head_grade", "tail_grade", "head_type", "tail_type"],
    "VariablePremises": ["drop_wf", "variable"], "VariableOutput": ["predecessor"],
    "VariableCertificate": ["construct"], "VariableBeta": ["contract", "from_link", "uniform"],
    "EquationStorage": ["store"], "FamilyStep": ["step", "uniform"],
}
library = "ManuscriptPassPreservation"
if args.substitution:
    src = src / "substitution"
    library = "ManuscriptPassSubstitution"
    claims = {
        "GradeSplice": ["initial", "lift", "initial_uniform", "lift_uniform"],
        "VariableErasure": ["endpoint", "generate"],
        "RedexErasure": ["open_redex", "from_substitution", "from_link", "uniform"],
    }
elif args.labels:
    src = src / "labels"
    library = "ManuscriptPassLabels"
    claims = {
        "CertificateLabels": ["build", "install", "var_row"],
        "LabelViews": ["inspect", "lambda", "conversion"],
        "Quotation": ["code_agrees", "labels_agree", "realize"],
        "PairedVariable": ["preserve", "uniform"],
        "ZeroPass": ["no_change", "paired", "uniform"],
    }
assert set(claims) == {p.stem for p in src.glob("*.v")}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


receipt = {"started": now(), "upstream": upstream, "claims": claims,
           "sources": {str(p.relative_to(root)): sha(p) for p in [*src.glob("*.v"), src / "dune", Path(__file__).resolve()]},
           "commands": []}


def save():
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


def run(label, command, cwd=out):
    argv = list(map(str, command))
    start = now()
    path = logs / (label + ".log")
    with path.open("wb") as dest:
        proc = subprocess.run(argv, cwd=cwd, env=env, stdout=dest, stderr=subprocess.STDOUT)
    receipt["commands"].append(dict(stage=label, argv=argv, cwd=str(cwd), start=start,
                                    end=now(), exit=proc.returncode, sha256=sha(path)))
    save()
    print(label, proc.returncode, flush=True)
    if proc.returncode:
        raise SystemExit(path.read_text(errors="replace")[-2000:])
    return path


for name, command in [("head", ["git", "-C", root, "rev-parse", "HEAD"]), ("rocq", ["rocq", "--version"]),
                      ("ocaml", ["ocamlc", "-version"]), ("dune", ["dune", "--version"])]:
    run(name, command)
lib = out / src.name
lib.mkdir()
stage = cache / "self_consistency/manuscript_step2"
roots = [(cache, "PTSrk"), (cache / "NormalizationComplexity", "PTSrk.NormalizationComplexity"),
         (cache / "Interpretation_of_R", "Interpretation_of_R"), (cache / "self_consistency", "PTSrk.SelfConsistency")]
roots += [(stage / path, name) for path, name in [
    ("arithmetic_decoration", "ManuscriptArithmeticDecoration"), ("arithmetic_equations", "ManuscriptArithmeticEquations"),
    ("arithmetic_typing", "ManuscriptArithmeticTyping"), ("arithmetic_pass", "ManuscriptArithmeticPass")]]
if args.labels:
    roots += [(stage / path, name) for path, name in [
        ("constant_separation", "PTSrk.FiniteObservations"),
        ("arithmetic_terminal", "ManuscriptArithmeticTerminal"), ("weak_head", "ManuscriptWeakHead")]]
if args.substitution or args.labels:
    roots.append((stage / "arithmetic_pass/preservation", "ManuscriptPassPreservation"))
roots.append((lib, library))
load = [arg for path, name in roots for arg in ("-Q", path, name)]
targets = [library + "." + name for name in claims]
for name in claims:
    path = lib / (name + ".v")
    shutil.copyfile(src / path.name, path)
    run(name, ["rocq", "compile", "-q", *load, path], lib)
audit = out / "Audit.v"
audit.write_text("Require " + " ".join(targets) + ".\n" + "".join(
    f"Check {target}.{claim}.\nPrint Assumptions {target}.{claim}.\n"
    for target, names in zip(targets, claims.values()) for claim in names))
checked = run("assumptions", ["rocq", "compile", "-q", *load, audit]).read_text()
receipt["closed_reports"] = checked.count("Closed under the global context")
assert receipt["closed_reports"] == sum(map(len, claims.values()))
kernel = ["rocq", "check", "-bytecode-compiler", "yes", "-o"]
checked = run("kernel", kernel + load + targets).read_text()
assert "Modules were successfully checked" in checked
libraries = re.findall(r"^Checking library: (.+)$", checked, flags=re.M)
assert set(targets).issubset(libraries)
receipt["libraries_checked"] = len(libraries)
receipt["objects"] = {p.name: sha(p) for p in lib.glob("*.vo")}
pristine = out / "pristine"
pristine.mkdir()
run("pristine-export", ["git", "-C", root, "archive", "-o", out / "upstream.tar", upstream, "theories", "dune-project"])
run("pristine-extract", ["tar", "-xf", out / "upstream.tar", "-C", pristine])
run("pristine-build", ["dune", "build", "--cache=disabled", "--root", pristine, "theories/Ranks.vo"], pristine)
baseline = run("pristine-kernel", kernel + ["-Q", pristine / "_build/default/theories", "PTSrk", "PTSrk.Ranks"], pristine).read_text()
assert "Modules were successfully checked" in baseline
context = checked.split("CONTEXT SUMMARY", 1)[1].strip()
assert context == baseline.split("CONTEXT SUMMARY", 1)[1].strip()
with tarfile.open(out / "logs.tar.gz", "w:gz") as archive:
    for path in [*sorted(logs.glob("*.log")), audit]:
        archive.add(path, path.name)
receipt.update(ended=now(), pristine_context_matches=True, context=context, logs_sha256=sha(out / "logs.tar.gz"))
save()
print(f"{len(libraries)} libraries, {receipt['closed_reports']} closed reports, pristine match", flush=True)
