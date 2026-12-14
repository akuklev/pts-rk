"""Freeze the terminal proof or the arithmetic pass and cut bounds for a fresh kernel check."""
import argparse
import re
import runpy
import shutil
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parents[4]
parser = argparse.ArgumentParser(description=__doc__)
selection = parser.add_mutually_exclusive_group()
selection.add_argument("--sort-separation", action="store_true", help="check numerical grade separation through signed equality")
selection.add_argument("--source-equality", action="store_true", help="check source equality families and their funded product construction")
selection.add_argument("--height-equality", action="store_true", help="check original equality at a certified branch height")
selection.add_argument("--converted-operator", action="store_true", help="check the principal body and signed conversion spine at a firing application")
selection.add_argument("--chosen-formations", action="store_true", help="check measured lookup, proof size, and the newest-variable application")
selection.add_argument("--source-typing-entry", action="store_true", help="check the source typing interface against the doubled-cut formula")
selection.add_argument("--source-operations", action="store_true", help="check zero-rank translation, scope, shift and substitution")
selection.add_argument("--source-setup", action="store_true", help="check source slots, canonical Bottom formation and the zero-rank translation")
selection.add_argument("--probe-entry", action="store_true", help="check the six-rule weakening and fresh application")
selection.add_argument("--pass-reserve", action="store_true", help="check the pass size and original cut-window deductions")
parser.add_argument("output", type=Path)
options = parser.parse_args()
out = options.output.resolve()
out.mkdir(parents=True)
checker = repo / "tools/check-step2-handoff.py"
shared = runpy.run_path(str(checker))
shutil.copyfile(checker, out / "checker.py")
shutil.copyfile(here.parent / "constant-separation/linux.py", out / "linux.py")
base = repo / "theories"
sc = "PTSrk.SelfConsistency"
nc = "PTSrk.NormalizationComplexity"
libraries = {
    "PTSrk": (base, []),
    nc: (base / "NormalizationComplexity", ["PTSrk"]),
    sc: (base / "self_consistency", ["PTSrk", nc, "Interpretation_of_R"]),
    "Interpretation_of_R": (base / "Interpretation_of_R", ["PTSrk"]),
}
for dune in (base / "self_consistency/manuscript_step2").rglob("dune"):
    stanza = dune.read_text()
    lib = re.search(r"\(rocq\.theory\s+\(name ([\w.]+)\)", stanza)
    deps = re.search(r"\(theories\s+([^()]+)\)", stanza)
    if lib and deps:
        libraries[lib[1]] = dune.parent, deps[1].split()
endpoint = "ManuscriptTerminalSeparation.StoppedContradiction"
reports = [endpoint + ".exclude", endpoint + ".universal",
           "ManuscriptTerminalSeparation.QueryRoom.from_typing", "ObserverContextWalk.Checked.contextual_action",
           "ObserverExpansionRoots.Roots.both", "ManuscriptCostedContext.TerminalAction.exclude"]
roots = [endpoint]
if options.converted_operator:
    roots = ["ManuscriptConvertedOperator.Spine"]
    reports = ["ManuscriptPrincipalLambda.Body.principal_data", "ManuscriptConvertedOperator.Path.join_size",
               "ManuscriptConvertedOperator.Path.append", "ManuscriptConvertedOperator.Spine.from_pair"]
elif options.chosen_formations:
    roots = ["ManuscriptChosenClassifier.ProofSize", "ManuscriptChosenClassifier.Representatives",
             "ManuscriptChosenClassifier.Telescope", "ManuscriptSourceDescendants.Binary",
             "ManuscriptNewestApplication.Write"]
    reports = ["ManuscriptSourceDescendants.Binary.from_occurrence", "ManuscriptSourceDescendants.SizeHeight.from_code",
               "ManuscriptChosenClassifier.ProofSize.measured", "ManuscriptChosenClassifier.ProofSize.closed_source",
               "ManuscriptChosenClassifier.Representatives.empty", "ManuscriptChosenClassifier.Representatives.select",
               "ManuscriptChosenClassifier.Telescope.extend", "ManuscriptChosenClassifier.Choice.agreement",
               "ManuscriptChosenClassifier.Bottom.from_formation", "ManuscriptNewestApplication.Write.from_original",
               "ManuscriptNewestApplication.Write.at_height"]
elif options.source_typing_entry:
    prefix = "ManuscriptFormationJoin."
    roots = [prefix + "TraceEndpoint"]
    reports = [prefix + item for item in (
        "TraceEndpoint.from_elaboration", "TraceEndpoint.from_matrix", "TraceEndpoint.at_models",
        "SelectedRoot.exclude", "SelectedRoot.funding", "TypedRoot.from_lift",
    )] + ["ManuscriptHeightEquality.TraceEntry.from_matrix_funded", "ManuscriptMeasuredBottom.Tagged.from_entry",
          "ManuscriptPositiveRouting.Accepted.lower", "ManuscriptRoundTerminal.Phased.from_source",
          "ManuscriptSourceSix.FormationJoin.from_packet", "ManuscriptArithmeticElaboration.SourceCapInduction.from_tree"]
if options.height_equality:
    prefix = "ManuscriptHeightEquality."
    roots = [prefix + "Endpoint", prefix + "Setup", "ManuscriptFormationHeight.Original", "ManuscriptHeightSchedule.ChildSlot"]
    reports = [prefix + name for name in (
        "Endpoint.at_height", "Endpoint.from_tree", "Setup.prepare", "Cases.original",
        "Rule.run", "Written.child", "Beta.construct", "AtHeight.open_stage",
    )] + ["ManuscriptFormationHeight.Original.from_tree", "ManuscriptFormationHeight.Construct.node",
          "ManuscriptFormationHeight.DepthView.child", "ManuscriptHeightSchedule.ChildSlot.funded",
          "ManuscriptErasedCutAgreement.Agreement.agrees"]
if options.source_equality:
    prefix = "ManuscriptUntaggedEquality."
    roots = [prefix + unit for unit in ("Instantiation", "Midpoint", "ProductStep", "Occurrence", "SourceDigit")]
    reports = [prefix + name for name in (
        "Instantiation.instantiate", "Midpoint.transitive_family", "ProductStep.product",
        "ProductFamilies.products", "StageAllocation.allocate", "StageShare.share",
        "SourceDigit.reserve", "Occurrence.small", "Occurrence.at_occurrence",
    )]
if options.source_operations:
    prefix = "ManuscriptSourceCoherence."
    roots = [prefix + unit for unit in ("ScopedSubstitute", "UntaggedTotal")]
    reports = [prefix + name for name in (
        "ScopedSubstitute.universal", "ScopedSubstitute.at_width", "UntaggedSubstitute.from_input",
        "UntaggedScope.from_rows", "UntaggedShift.from_shift", "ShiftCode.code", "LiftReplacement.shifted",
        "UntaggedFunction.unique", "UntaggedTotal.from_scope", "Untagged.build",
    )]
if options.source_setup:
    roots = ["ManuscriptSourceCoherence.UntaggedTotal", "ManuscriptBottomFormation.Budget",
             "ManuscriptPassSize.SourceSlots"]
    reports = ["ManuscriptSourceCoherence.UntaggedTotal.from_scope", "ManuscriptSourceCoherence.UntaggedRows.join",
               "ManuscriptSourceCoherence.Untagged.build", "ManuscriptBottomFormation.Budget.room",
               "ManuscriptBottomFormation.Classifier.from_models", "ManuscriptBottomFormation.Original.tree",
               "ManuscriptPassSize.SourceSlots.reserve", "ManuscriptPassSize.SourceSlots.fits"]
if options.sort_separation:
    prefix = "ManuscriptSortSeparation."
    roots = [prefix + "Endpoint"]
    reports = [prefix + item for item in (
        "Endpoint.separate", "Endpoint.decoded", "Endpoint.universal", "Stages.monotonic", "Edge.step", "Propagation.steps",
    )] + ["ObserverContextWalk.Checked.contextual_action", "ManuscriptArithmeticTransport.EqualityTransport.transfer"]
if options.pass_reserve:
    prefix = "ManuscriptPassSize."
    roots = [prefix + unit for unit in ("PassMass", "PassSpace", "RankWindow")]
    reports = [prefix + item for item in ("PassMass.node", "PassMass.fire", "PassSpace.fixed_height",
               "PassSpace.from_entry", "StageBudget.fits", "StageBudget.from_root", "TraceWindow.from_funded",
               "TraceRoot.from_matrix", "RankReserve.positions", "RankWindow.from_matrix")]
if options.probe_entry:
    prefix = "ManuscriptProbeTelescope."
    roots = [prefix + "ClosedProbe"]
    reports = [prefix + item for item in (
        "ClosedProbe.universal", "ClosedProbe.construct", "ClosedProbe.at_receiver",
        "Weakening.from_typing", "Weakening.replay", "WeakBinder.lift", "TypedContext.from_typing",
        "TypingInduction.over_typing", "ProbeAllocation.from_typing", "ProbeSetup.prepare",
    )] + ["ManuscriptProbeEntry.ProbeApplication.apply_fresh", "ManuscriptProbeDepth.DepthEndpoint.signed",
          "ManuscriptProbeDepth.DomainScope.binary"]
plan = "(lang dune 3.23)\n(using rocq 0.13)\n"
enabled = set()
pending = [r.rpartition(".")[0] for r in roots]
while pending:
    lib = pending.pop()
    if lib in enabled or lib in {"Stdlib", "Equations", "Ltac2"}:
        continue
    enabled.add(lib)
    pending.extend(libraries[lib][1])
for part, names in [("candidate", sorted(enabled)), ("upstream", ["PTSrk"])]:
    tree = out / part
    tree.mkdir()
    (tree / "dune-project").write_text(plan)
    for lib in names:
        (tree / lib).mkdir()
        deps = " ".join(dict.fromkeys(["Stdlib", "Equations", *libraries[lib][1]]))
        (tree / lib / "dune").write_text(f"(rocq.theory (name {lib}) (theories {deps}))\n")
pristine = shared["BASELINE"]
paths = subprocess.check_output(["git", "ls-tree", "--name-only", f"{pristine}:theories"], cwd=repo, text=True)
for name in paths.splitlines():
    if name.endswith(".v"):
        raw = subprocess.check_output(["git", "show", f"{pristine}:theories/{name}"], cwd=repo)
        (out / "upstream/PTSrk" / name).write_bytes(raw)
pending = list(roots)
used = set()
while pending:
    mod = pending.pop()
    if mod in used:
        continue
    used.add(mod)
    lib, _, name = mod.rpartition(".")
    source = libraries[lib][0] / (name + ".v")
    dest = out / "candidate" / lib / source.name
    shutil.copyfile(source, dest)
    code = dest.read_text()
    for dep, units in re.findall(r"\bFrom\s+([\w.]+)\s+Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.", code, re.M):
        if dep in enabled:
            for unit in units.replace("-(notations)", "").split():
                if not (libraries[dep][0] / (unit + ".v")).is_file():
                    raise ValueError(f"{source}: unresolved project import {dep}.{unit}")
                pending.append(dep + "." + unit)
    for units in re.findall(r"^Require (?:Import |Export )?([\w\s.]+?)\.(?=\s|$)", code, re.M):
        for unit in units.split():
            dep, _, name = unit.rpartition(".")
            dep = dep or lib
            if dep in enabled and (libraries[dep][0] / (name + ".v")).is_file():
                pending.append(dep + "." + name)
assert all(r.rpartition(".")[0] in used for r in reports)
(out / "reports.v").write_text(f"Require {' '.join(roots)}.\n" + "".join(
    f'Goal True. idtac "BEGIN {r}". Abort.\nPrint Assumptions {r}.\nGoal True. idtac "END {r}". Abort.\n'
    for r in reports))
sources = {str(p.relative_to(out)): shared["digest"](p) for p in sorted(out.rglob("*")) if p.is_file()}
shared["write_json"](out / "inventory.json", dict(roots=roots, reports=reports, pristine=pristine,
                     project_modules=sorted(used), libraries=sorted(enabled), sources=sources))
print(f"Packaged {len(used)} candidate modules.")
