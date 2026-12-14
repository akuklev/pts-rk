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
stages.add_argument("--lookup", action="store_true", help="check classifier lookups across a binder")
stages.add_argument("--deleted", action="store_true", help="check the selected classifier at a deleted index")
stages.add_argument("--integration", action="store_true", help="check the fixed telescope and signed certificate joins together")
stages.add_argument("--clients", action="store_true", help="check the constructive deletion and pass output clients")
stages.add_argument("--compression", action="store_true", help="check scratch-independent lookup, erased cuts and contextual substitution")
stages.add_argument("--signed-walk", action="store_true", help="check signed substitution and the conversion, abstraction and selected-variable actions")
stages.add_argument("--typed-rules", action="store_true", help="check product formation and paid selected deletion for every operand constructor")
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
elif args.lookup:
    src = src / "lookup"
    library = "ManuscriptPassLookup"
    claims = {
        "BinderLookup": ["shifted_classifier", "previous_shift", "store_lookup", "newest", "older"],
        "BinderResult": ["construct", "uniform"],
    }
elif args.deleted:
    src = src / "deleted"
    library = "ManuscriptPassDeleted"
    claims = {"DeletedIndex": ["newest", "lift", "selected"], "SelectedLookup": ["small", "use", "initial", "extend", "uniform"]}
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
groups = {library: (src, claims)}
if args.integration:
    groups = {
        "ManuscriptPassTelescope": (src / "telescope", {
            "LookupBanks": ["move"], "Survivors": ["small", "use", "initial"],
            "SurvivorStep": ["head", "inner", "older"], "SurvivorLift": ["extend", "uniform"]}),
        "ManuscriptPassJoins": (src / "joins", {
            "BetaJoin": ["paid", "finish", "both"], "PassErasure": ["append", "contracta", "fire", "families"],
            "CertificateJoin": ["application", "conversion"]}),
    }
if args.clients:
    groups = {
        "ManuscriptPassVariableDeletion": (src / "variables", {
            "SelectedBank": ["extend"], "Contexts": ["initial", "extend"], "Branches": ["below", "equal", "above"],
            "Principal": ["cases", "from_certificate"], "Recovered": ["lookup", "paired", "uniform"],
            "RoundLookup": ["put"]}),
        "ManuscriptPassOutputs": (src / "outputs", {
            "ErasedOutput": ["selected", "fired", "classifier"], "Retained": ["paid", "rebuild", "from_path"],
            "DeletedApplication": ["cost", "square", "application"], "CutBeta": ["root"]}),
    }
if args.compression:
    groups = {
        "ManuscriptPassCompactLookup": (src / "compact", {
            "DonorLookup": ["from_donors", "at_round"]}),
        "ManuscriptPassCompactErasure": (src / "compact_erasure", {
            "ErasedCut": ["agree", "select", "from_fields"], "PassCuts": ["local_row", "fired", "classifier"]}),
        "ManuscriptPassSignedCut": (src / "signed_cut", {
            "ParentView": ["both"], "PaidStep": ["put", "read"], "ContextParent": ["store", "route"],
            "EndpointScopes": ["endpoints"], "Midpoint": ["construct"],
            "SignedJoins": ["reflexive_row", "unary_row", "trans_rows"]}),
    }
if args.signed_walk:
    groups = {"ManuscriptPassSignedWalk": (src / "signed_walk", {
        "OffsetOperand": ["initial", "enter", "at_offset"], "Frame": ["output_scope"], "History": ["prior"],
        "Composition": ["unary", "trans"], "SignedCases": ["refl", "unary", "trans"], "UnderParent": ["parent"],
        "Contract": ["beta"], "Clauses": ["run"], "Induction": ["with_beta"], "Walk": ["walk"],
        "Selection": ["row"], "Converted": ["equation"], "Allocation": ["open_tables"], "RoundFunds": ["fund"],
        "Install": ["write"], "RoundInputs": ["move"], "RoundEquation": ["equation", "write"],
    }), "ManuscriptPassDeletedRules": (src / "deleted_rules", {
        "LambdaTyping": ["write"], "LambdaWires": ["full", "labels"], "BinderInstall": ["resident", "write"],
        "Abstraction": ["write"],
    }), "ManuscriptPaidConversion": (src / "paid_conversion", {
        "Choice": ["with_substitution", "choose"], "OperandScope": ["fits", "recover"], "Seed": ["depth", "move"],
        "SelectedPath": ["equation"], "Choices": ["both"], "Payment": ["with_erased"], "ConversionCase": ["signed", "write"],
    }), "ManuscriptOperandConstructors": (src / "operand_weakening/compound", {
        "Receiver": ["variable"],
    }), "ManuscriptDeletedOperand": (src / "deleted_operand", {
        "Selected": ["reuse", "variable"],
    })}
if args.typed_rules:
    # Rebuild the operand walk and its small source dependencies in dependency
    # order, with the names from the repository stanzas. In the working tree
    # some independent theory roots are physically nested inside other roots.
    directories = {
        "ManuscriptOperandWeakening": src / "operand_weakening",
        "ManuscriptOperandConstructors": src / "operand_weakening/compound",
        "ManuscriptOperandScope": src / "operand_weakening/scope",
        "ManuscriptOperandInsertion": src / "operand_weakening/telescope",
        "ManuscriptOperandWalk": src / "operand_weakening/walk",
        "ManuscriptDeletedOperand": src / "deleted_operand",
        "ManuscriptDeletedFormation": src / "deleted_formation",
        "ManuscriptDeletedCompound": src / "deleted_compound",
    }
    roots_to_check = {
        "ManuscriptOperandWalk.Six": ["insert"],
        "ManuscriptOperandWalk.Funded": ["weaken"],
        "ManuscriptOperandWalk.Endpoint": ["younger"],
        "ManuscriptDeletedOperand.Selected": ["reuse"],
        "ManuscriptDeletedFormation.Formation": ["resident"],
        "ManuscriptDeletedFormation.Product": ["write"],
        "ManuscriptDeletedCompound.Compound": ["selected"],
        "ManuscriptDeletedCompound.Entered": ["selected"],
        "ManuscriptDeletedCompound.Paid": ["from_child"],
        "ManuscriptDeletedCompound.AtBinder": ["write"],
    }
    visited = set()
    groups = {name: (folder, {}) for name, folder in directories.items()}
    def visit(library, module):
        key = library + "." + module
        if key in visited:
            return
        visited.add(key)
        path = directories[library] / (module + ".v")
        for lib, imports in re.findall(r"From\s+([\w.]+)\s+Require\s+(?:(?:Import|Export)\s+)?([\w\s]+)\.", path.read_text()):
            if lib in directories:
                for imported in imports.split():
                    visit(lib, imported)
        groups[library][1][module] = roots_to_check.get(key, [])
    for key in roots_to_check:
        visit(*key.split("."))
    for library in ("ManuscriptDeletedCompound", "ManuscriptDeletedFormation"):
        assert set(groups[library][1]) == {p.stem for p in directories[library].glob("*.v")}
for name, (folder, modules) in groups.items():
    if args.typed_rules:
        assert modules and all((folder / (m + ".v")).is_file() for m in modules)
    elif name == "ManuscriptOperandConstructors":
        # One source dependency is rebuilt to preserve its registered logical name.
        assert set(modules) == {"Receiver"} and (folder / "Receiver.v").is_file()
    else:
        assert set(modules) == {p.stem for p in folder.glob("*.v")}
inputs = [p for folder, modules in groups.values()
          for p in [*(folder / (m + ".v") for m in modules), folder / "dune"]]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


receipt = {"started": now(), "upstream": upstream, "claims": {name: modules for name, (_, modules) in groups.items()},
           "sources": {str(p.relative_to(root)): sha(p) for p in [*inputs, Path(__file__).resolve()]},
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

stage = cache / "self_consistency/manuscript_step2"
roots = [(cache, "PTSrk"), (cache / "NormalizationComplexity", "PTSrk.NormalizationComplexity"),
         (cache / "Interpretation_of_R", "Interpretation_of_R"), (cache / "self_consistency", "PTSrk.SelfConsistency")]
roots += [(stage / path, name) for path, name in [
    ("arithmetic_decoration", "ManuscriptArithmeticDecoration"), ("arithmetic_equations", "ManuscriptArithmeticEquations"),
    ("arithmetic_typing", "ManuscriptArithmeticTyping"), ("arithmetic_pass", "ManuscriptArithmeticPass")]]
if args.labels or args.deleted:
    roots += [(stage / path, name) for path, name in [
        ("constant_separation", "PTSrk.FiniteObservations"),
        ("arithmetic_terminal", "ManuscriptArithmeticTerminal"), ("weak_head", "ManuscriptWeakHead")]]
if args.substitution or args.labels or args.lookup or args.deleted:
    roots.append((stage / "arithmetic_pass/preservation", "ManuscriptPassPreservation"))
if args.deleted:
    roots += [(stage / "arithmetic_pass/preservation" / path, name)
              for path, name in [("labels", "ManuscriptPassLabels"), ("lookup", "ManuscriptPassLookup")]]
if args.integration or args.clients or args.compression or args.signed_walk or args.typed_rules:
    # Resolve the logical names declared by the in-tree Dune stanzas.
    packages = {}
    for base in [root / "theories", root / "vendor"]:
        for stanza in base.rglob("dune"):
            contents = stanza.read_text()
            declaration = re.search(r"\((?:rocq|coq)\.theory\s+\(name\s+([^\s)]+)", contents)
            if declaration:
                dependencies = re.search(r"\(theories\s+([^)]*)\)", contents)
                packages[declaration[1]] = (stanza.parent, dependencies[1].split() if dependencies else [])
    selected = set()
    def include(name):
        if name in selected or name not in packages:
            return
        selected.add(name)
        for dependency in packages[name][1]:
            include(dependency)
    for name in groups:
        include(name)
    roots = [(cache.parent / packages[name][0].relative_to(root), name) for name in
             sorted(selected - groups.keys(), key=lambda n: (len(packages[n][0].parts), n))]
targets = []
probes = []
objects = {}
for name, (folder, modules) in groups.items():
    lib = out / folder.name
    lib.mkdir()
    roots.append((lib, name))
    for module, theorems in modules.items():
        target = name + "." + module
        targets.append(target)
        probes.extend(target + "." + theorem for theorem in theorems)
        path = lib / (module + ".v")
        shutil.copyfile(folder / path.name, path)
        assert sha(path) == receipt["sources"][str((folder / path.name).relative_to(root))]
        objects[target] = path
load = [arg for directory, name in roots for arg in ("-Q", directory, name)]
for target, path in objects.items():
    run(target if args.typed_rules else path.stem, ["rocq", "compile", "-q", *load, path], path.parent)
audit = out / "Audit.v"
audit.write_text("Require " + " ".join(targets) + ".\n" + "".join(
    f"Check {name}.\nPrint Assumptions {name}.\n" for name in probes))
checked = run("assumptions", ["rocq", "compile", "-q", *load, audit]).read_text()
receipt["closed_reports"] = checked.count("Closed under the global context")
assert receipt["closed_reports"] == len(probes)
kernel = ["rocq", "check", "-bytecode-compiler", "yes", "-o"]
checked = run("kernel", kernel + load + targets).read_text()
assert "Modules were successfully checked" in checked
libraries = re.findall(r"^Checking library: (.+)$", checked, flags=re.M)
assert set(targets).issubset(libraries)
receipt["libraries_checked"] = len(libraries)
receipt["objects"] = {target: sha(path.with_suffix(".vo")) for target, path in objects.items()}
pristine = out / "pristine"
pristine.mkdir()
run("pristine-export", ["git", "-C", root, "archive", "-o", out / "upstream.tar", upstream, "theories", "dune-project"])
run("pristine-extract", ["tar", "-xf", out / "upstream.tar", "-C", pristine])
run("pristine-build", ["dune", "build", "-j", "1", "--cache=disabled", "--root", pristine, "theories/Ranks.vo"], pristine)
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
