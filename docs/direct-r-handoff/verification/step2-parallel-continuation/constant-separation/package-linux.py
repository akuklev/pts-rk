"""Package exactly the project source dependencies from a fresh macOS audit."""
import argparse
import json
import runpy
import shutil
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("audit",type=Path)
parser.add_argument("output",type=Path)
arg = parser.parse_args()
here = Path(__file__).resolve().parent
repo = here.parents[4]
base = arg.output.resolve()
base.mkdir(parents=True)
check = repo/"tools/check-step2-handoff.py"
shared = runpy.run_path(str(check))
shutil.copy(check,base/"checker.py")
shutil.copy(here/"linux.py",base)
shutil.copy(arg.audit/"reports.v",base)
candidate = "PTSrk.FiniteObservations"
namespaces = {"theories":("PTSrk",[]), "theories/Interpretation_of_R":("Interpretation_of_R",["PTSrk"]),
    "theories/NormalizationComplexity":("PTSrk.NormalizationComplexity",["PTSrk"]),
    "theories/self_consistency":("PTSrk.SelfConsistency",["PTSrk","Interpretation_of_R","PTSrk.NormalizationComplexity"]),
    "theories/self_consistency/manuscript_step2/constant_separation":(candidate,["PTSrk","PTSrk.SelfConsistency"]),
    "theories/self_consistency/manuscript_step2/weak_head":("ManuscriptWeakHead",["PTSrk","PTSrk.SelfConsistency","PTSrk.NormalizationComplexity","Interpretation_of_R",candidate]),
    "theories/self_consistency/manuscript_step2/source_decoration":("ManuscriptSourceDecoration",["PTSrk","PTSrk.SelfConsistency","PTSrk.NormalizationComplexity","ManuscriptWeakHead"])}
modules = []
namespaces.update({
    "theories/self_consistency/manuscript_step2/observation_cost": (
        "ManuscriptObservationCost", ["PTSrk", "PTSrk.SelfConsistency", candidate]),
    "theories/self_consistency/manuscript_step2/costed_terminal": (
        "ManuscriptCostedTerminal", ["PTSrk.SelfConsistency", candidate, "ManuscriptObservationCost",
                                     "ManuscriptArithmeticEquations", "ManuscriptArithmeticTyping",
                                     "ManuscriptArithmeticTerminal", "ManuscriptArithmeticTransport"]),
    "theories/self_consistency/manuscript_step2/observer_expansion": (
        "ObserverExpansion", ["PTSrk", "PTSrk.SelfConsistency", candidate]),
    "theories/self_consistency/manuscript_step2/costed_context": (
        "ManuscriptCostedContext", ["PTSrk.SelfConsistency", candidate, "ManuscriptObservationCost", "ObserverExpansion",
                                    "ManuscriptObserverWindow", "ManuscriptCostedTerminal", "ManuscriptArithmeticTerminal",
                                    "ManuscriptArithmeticTransport", "ManuscriptRawObservation"]),
    "theories/self_consistency/manuscript_step2/observer_window": (
        "ManuscriptObserverWindow", ["PTSrk.SelfConsistency", candidate, "ManuscriptObservationCost", "ObserverExpansion"]),
    "theories/self_consistency/manuscript_step2/raw_observation": (
        "ManuscriptRawObservation", ["PTSrk.SelfConsistency", candidate, "ManuscriptArithmeticEquations",
                                    "ManuscriptArithmeticTyping", "ManuscriptArithmeticTransport",
                                    "ManuscriptArithmeticTerminal", "ObserverExpansion"]),
    "theories/self_consistency/manuscript_step2/arithmetic_decoration": (
        "ManuscriptArithmeticDecoration", ["PTSrk", "PTSrk.SelfConsistency", "ManuscriptSourceDecoration", "ManuscriptWeakHead"]),
    "theories/self_consistency/manuscript_step2/arithmetic_terminal": (
        "ManuscriptArithmeticTerminal", ["PTSrk.SelfConsistency", candidate]),
    "theories/self_consistency/manuscript_step2/arithmetic_equations": (
        "ManuscriptArithmeticEquations", ["PTSrk", "PTSrk.SelfConsistency"]),
    "theories/self_consistency/manuscript_step2/arithmetic_typing": (
        "ManuscriptArithmeticTyping", ["PTSrk", "PTSrk.SelfConsistency", "ManuscriptArithmeticEquations",
                                      "ManuscriptWeakHead", "ManuscriptArithmeticTerminal"]),
    "theories/self_consistency/manuscript_step2/arithmetic_transport": (
        "ManuscriptArithmeticTransport", ["PTSrk.SelfConsistency", "ManuscriptArithmeticEquations",
                                         "ManuscriptArithmeticTerminal", "ManuscriptArithmeticTyping"]),
})
for key in ["candidate","upstream"]:
    src = base/key
    src.mkdir()
    (src/"dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
    inputs = (json.loads((arg.audit/"objects.json").read_text()) if key=="candidate" else
        {str(p.relative_to(arg.audit/"upstream-sources")):None for p in (arg.audit/"upstream-sources/theories").glob("*.v")})
    for rel,record in inputs.items():
        path = Path(rel)
        lib,deps = namespaces[str(path.parent)]
        target = src/lib
        if not target.is_dir():
            target.mkdir()
            (target/"dune").write_text(f"(rocq.theory (name {lib}) (theories Stdlib Equations {' '.join(deps)}))\n")
        frozen = arg.audit/"candidate-sources"
        original = ((frozen if frozen.is_dir() else repo) if key=="candidate" else arg.audit/"upstream-sources")/path
        if record:
            assert shared["digest"](original)==record["source_sha256"],rel
            modules.append(lib+"."+path.stem)
        shutil.copyfile(original,target/path.name)
receipt = json.loads((arg.audit/"result.json").read_text())
sources = {str(p.relative_to(base)):shared["digest"](p) for p in base.rglob("*") if p.is_file()}
shared["write_json"](base/"inventory.json",dict(sources=sources,project_modules=modules,
    roots=receipt["roots"],
    libraries=[lib for lib,deps in namespaces.values()],pristine=receipt["pristine"],reports=receipt["reports"]))
