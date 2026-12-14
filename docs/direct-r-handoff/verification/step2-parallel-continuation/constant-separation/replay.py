"""Rebuild finite observations, original-source elaboration and the bounded active pass."""
import argparse
import os
import re
import runpy
import shutil
from pathlib import Path

repo = Path(__file__).resolve().parents[5]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("output", type=Path)
p.add_argument("--arithmetic-tags", action="store_true", help="also check the uniform EA subject tagger")
p.add_argument("--terminal", action="store_true", help="also check the EA fresh-variable test")
p.add_argument("--typed-terminal", action="store_true", help="check the coded six-rule terminal classification")
p.add_argument("--transport", action="store_true", help="also check signed observation transport and its fresh endpoint")
p.add_argument("--observer-table", action="store_true", help="also check construction from bounded observer witnesses")
p.add_argument("--raw-observation", action="store_true", help="also check contextual observation reconstruction")
p.add_argument("--measured", action="store_true", help="also check the structural-cost terminal deduction")
p.add_argument("--reallocation", action="store_true", help="also check exact fixed-window replay of both observation tables")
p.add_argument("--paid-context", action="store_true", help="also check the measured parent constructors and terminal receiver")
args = p.parse_args()
if args.paid_context:
    args.reallocation = True
if args.reallocation:
    args.measured = True
if args.measured:
    args.raw_observation = True
if args.raw_observation:
    args.observer_table = True
if args.observer_table:
    args.transport = True
if args.transport:
    args.typed_terminal = True
work = args.output.resolve()
work.mkdir(parents=True)
lib = Path("theories/self_consistency/manuscript_step2/constant_separation")
namespace = "PTSrk.FiniteObservations"
shared = runpy.run_path(str(repo/"tools/check-step2-handoff.py"))
home = Path(os.environ.get("DIRECT_R_LOCAL_HOME", Path.home()/".local/share/pts-rk-ci"))
env = dict(os.environ, PATH=f"{home}/bin:{os.environ['PATH']}", OPAMROOT=str(home/"opam"),
           OPAMSWITCH=os.environ.get("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci"))
checks = shared["Checks"](work, env)
run = checks.run
save = shared["write_json"]
versions = run("pins", ["opam","list","--installed","--short","--columns=name,version",
                        *shared["PINNED"]], repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in shared["PINNED"]) == shared["PINNED"]
pristine, src = shared["snapshot"](checks, repo, shared["BASELINE"], "upstream",
                                    ["dune-project","theories"])
dune = ["opam","exec","--","dune","build","--cache=disabled","--display=short","--no-buffer","-j","4"]
up = work/"pristine-build"
run("pristine-build", dune+["--root",src,"--build-dir",up,"theories/Ranks.vo"], src)
baseline, pristine_count = shared["kernel"](checks,"pristine",src,up,"PTSrk.Ranks",["PTSrk.Ranks"])
source_lib = lib.parent / "source_decoration"
weak_lib = lib.parent / "weak_head"
targets = {
    namespace: (lib, ["SourceObservations", "CostHistory", "VariableCut", "LookupAgreement"]),
    "ManuscriptSourceDecoration": (source_lib, ["OriginalChecker", "BinaryPass"]),
}
if args.arithmetic_tags:
    targets["ManuscriptArithmeticDecoration"] = (lib.parent / "arithmetic_decoration", ["TagInduction", "OriginalRows"])
if args.terminal or args.typed_terminal:
    targets["ManuscriptArithmeticTerminal"] = (lib.parent / "arithmetic_terminal", ["Observability"])
if args.typed_terminal:
    targets["ManuscriptArithmeticTyping"] = (lib.parent / "arithmetic_typing", ["TypingRows", "SixCode", "TerminalClassifier"])
if args.transport:
    targets["ManuscriptArithmeticTransport"] = (lib.parent / "arithmetic_transport", ["FreshContradiction"])
if args.observer_table:
    targets["ManuscriptArithmeticTransport"][1].append("ObserverEndpoint")
if args.raw_observation:
    targets["ManuscriptRawObservation"] = (lib.parent / "raw_observation", [
        "ProbeFormation", "ProductHead", "AnnotationWindow", "ApplicationFrame", "LambdaFrame"])
if args.measured:
    targets["ManuscriptCostedTerminal"] = (lib.parent / "costed_terminal", ["MeasuredEndpoint"])
if args.reallocation:
    targets["ManuscriptObserverWindow"] = (lib.parent / "observer_window", ["AcceptedWindow"])
if args.paid_context:
    targets["ManuscriptObserverWindow"][1].append("CostFormation")
    targets["ManuscriptCostedContext"] = (lib.parent / "costed_context", ["FixedStep", "Scratch"])
roots = [f"{ns}.{name}" for ns, (_, names) in targets.items() for name in names]
candidate = work / "candidate-sources"
candidate.mkdir()
for name in ("dune-project", "pts-rk.opam"):
    if (repo / name).is_file():
        shutil.copyfile(repo / name, candidate / name)
for path in (repo / "theories").rglob("*"):
    if path.is_file() and (path.suffix == ".v" or path.name == "dune"):
        saved = candidate / path.relative_to(repo)
        saved.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, saved)
build = work / "build"
run("candidate-build", dune + ["--root", candidate, "--build-dir", build] +
    [path / (name + ".vo") for path, names in targets.values() for name in names], candidate)
typed_terminal = ("ClassifierGraph", "GradeInduction", "HeadFacts", "ProbeLookup", "SixCode",
                  "StoppedHead", "TerminalCases", "TerminalClassifier", "TypingProgram", "TypingRows", "TypingViews")
if args.transport:
    typed_terminal += ("ErasureFunction", "ErasureFunctionCompare", "ErasureFunctionRows", "ErasureFunctionViews")
transport = ("EqualityTransport", "EquationView", "FreshContradiction", "FundedTerminal", "MarkerStates",
             "PhysicalBudget", "TraceActions")
if args.observer_table:
    transport += ("BoundedObservation", "ExactFiniteSet", "ObservationGrid", "ObservationReserve",
                  "ObservationStages", "ObserverEndpoint", "ObserverTable", "StepWitnesses")
audit_modules = {
    "ManuscriptObserverWindow": ("FormationWindow", "AccessCases", "AccessWindow", "VariableParts", "WindowPrices",
                                 "ReplayNodes", "TreeWindow", "CostWindow", "AcceptedWindow"),
    "ManuscriptArithmeticTyping": typed_terminal,
    "ManuscriptArithmeticTransport": transport,
    "ManuscriptCostedTerminal": ("CostRows", "MarkerCost", "MeasuredStages", "MeasuredTable", "MeasuredStep", "MeasuredEndpoint"),
    "ManuscriptRawObservation": ("ProbeFormation", "ProductHead", "Annotation", "AnnotationWindow",
                                 "ArgumentCases", "ArgumentMap", "ApplicationFrame", "LambdaFrame"),
}
if args.paid_context:
    audit_modules["ManuscriptObserverWindow"] += ("CostFormation",)
    audit_modules["ManuscriptCostedContext"] = ("BoundedPair", "FixedStep", "PaidContext", "PairedNodes", "Quadratic", "Scratch", "WindowWrite")
modules = {}
for ns, (path, _) in targets.items():
    directory = candidate / path
    sources = ([directory / (name + ".v") for name in audit_modules[ns]]
               if ns in audit_modules else sorted(directory.glob("*.v")))
    modules.update((f"{ns}.{source.stem}", source) for source in sources)
reports = [mod+"."+label for mod, f in modules.items()
           for label in re.findall(r"^Print Assumptions (\w+)\.", f.read_text(), re.M)]
source = work / "reports.v"
source.write_text("".join(f"Require {mod}.\n" for mod in modules) +
                  "".join(f'Goal True. idtac "BEGIN {r}". Abort.\nPrint Assumptions {r}.\n'
                          f'Goal True. idtac "END {r}". Abort.\n' for r in reports))
theories = build/"default/theories"
maps = [("PTSrk",theories),("Interpretation_of_R",theories/"Interpretation_of_R"),
        ("PTSrk.NormalizationComplexity",theories/"NormalizationComplexity"),
        ("PTSrk.SelfConsistency",theories/"self_consistency"),(namespace,build/"default"/lib),
        ("ManuscriptWeakHead",build/"default"/weak_lib),("ManuscriptSourceDecoration",build/"default"/source_lib)]
maps.extend((ns,build/"default"/path) for ns,(path,_) in targets.items() if ns not in dict(maps))
if args.typed_terminal:
    maps.append(("ManuscriptArithmeticEquations", build/"default"/lib.parent/"arithmetic_equations"))
if args.raw_observation:
    maps.append(("ObserverExpansion", build/"default"/lib.parent/"observer_expansion"))
if args.measured:
    maps.append(("ManuscriptObservationCost", build/"default"/lib.parent/"observation_cost"))
flags = [arg for name, path in maps for arg in ("-Q",path,name)]
run("reports", ["opam","exec","--","rocq","repl","-q","-batch",*flags,"-l",source],work)
raw = (work/"reports.log").read_text()
for label in reports:
    assert re.search(r"BEGIN "+re.escape(label)+r"\s+Closed under the global context\s+END "+re.escape(label),raw)
kernel = run("candidate-kernel",["opam","exec","--","rocq","check","-o","-bytecode-compiler","yes",
                                 *flags,*roots],work).read_bytes()
assert b"Modules were successfully checked" in kernel and kernel[kernel.index(b"CONTEXT SUMMARY"):] == baseline
checked = set(re.findall(rb"^Checking library: (\S+)\s*$",kernel,re.M))
assert all(n.encode() in checked for n in modules)
objects = shared["source_map"](candidate,build)
save(work/"objects.json",objects)
report = dict(checked=len(checked),pristine_checked=pristine_count,pristine=pristine,reports=reports,roots=roots,
              inventory_sha256=shared["digest"](work/"objects.json"),context_matches=True)
save(work/"result.json",report)
print(report,flush=True)
