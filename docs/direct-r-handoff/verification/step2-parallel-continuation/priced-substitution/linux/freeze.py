"""Freeze the module-level import closure of the selected native priced proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tarfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
common = repo / "tools/check-step2-handoff.py"
baseline = runpy.run_path(str(common))["BASELINE"]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("out", type=Path)
parser.add_argument("units", nargs="+")
args = parser.parse_args()
out = args.out.resolve()
out.mkdir(parents=True)
lib = "ManuscriptPricedSubstitution"
theories = repo / "theories"
dirs = {"PTSrk": theories, "PTSrk.SelfConsistency": theories / "self_consistency",
        "PTSrk.NormalizationComplexity": theories / "NormalizationComplexity",
        "Interpretation_of_R": theories / "Interpretation_of_R"}
for stanza in sorted((theories / "self_consistency/manuscript_step2").rglob("dune")):
    found = re.search(r"\(rocq\.theory\s+\(name ([\w.]+)\)", stanza.read_text())
    if found:
        dirs[found[1]] = stanza.parent
roots = [f"{lib}.{unit}" for unit in args.units]
reports = []
originals = {}
external = {"Equations", "Stdlib", "Corelib", "Ltac2", "Coq"}
stmt = re.compile(r"(?:^|(?<=\.))\s*(?:From\s+([\w.]+)\s+)?Require\s+(?:(?:Import|Export)\s+)?(.+?)\.(?=\s|$)", re.S)

def imports(text, owner):
    # A nested Rocq comment may itself quote a Require command.
    chunks = re.split(r"(\(\*|\*\))", text)
    depth = 0
    code = []
    for chunk in chunks:
        if chunk == "(*":
            depth += 1
        elif chunk == "*)":
            depth -= 1
        elif depth == 0:
            code.append(chunk)
    for group, words in stmt.findall(" ".join(code)):
        for word in words.replace("-(notations)", "").split():
            path = f"{group}.{word}" if group else word
            if path.split(".", 1)[0] in external:
                continue
            if not group and "." not in path and not (dirs[owner]/(path+".v")).is_file():
                prefix = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci/lib/coq/user-contrib/Stdlib"
                if any(prefix.rglob(path+".vo")):
                    continue
            if "." not in path:
                path = f"{owner}.{path}"
            yield path

def snapshot(name, selected):
    todo = list(selected)
    units = set()
    edges = {}
    while todo:
        key = todo.pop()
        if key in units:
            continue
        owner, unit = key.rsplit(".", 1)
        source = dirs[owner] / (unit + ".v")
        rel = source.relative_to(repo)
        data = (subprocess.check_output(["git","show",f"{baseline}:{rel}"], cwd=repo)
                if name == "upstream" else source.read_bytes())
        d = out / name / owner
        d.mkdir(parents=True, exist_ok=True)
        (d / source.name).write_bytes(data)
        originals[str(Path(name)/owner/source.name)] = str(rel)
        units.add(key)
        deps = list(imports(data.decode(), owner))
        edges.setdefault(owner, set()).update(x.rsplit(".", 1)[0] for x in deps if x.rsplit(".", 1)[0] != owner)
        todo.extend(deps)
        if name == "candidate" and owner == lib:
            for decl in re.findall(r"^Print Assumptions ([\w.']+)\.", data.decode(), re.M):
                reports.append(f"{key}.{decl}")
    for owner, deps in edges.items():
        name_list = " ".join(["Stdlib", "Equations", *sorted(deps)])
        (out/name/owner/"dune").write_text(f"(rocq.theory (name {owner}) (theories {name_list}))\n")
    (out/name/"dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
    return sorted(units)

pristine = snapshot("upstream", ["PTSrk.Ranks"])
candidate = snapshot("candidate", roots)
reports.sort()
assert reports and set(roots) <= set(candidate)
(out/"reports.v").write_text("Require " + " ".join(roots) + ".\n" + "".join(
    f'Goal True. idtac "BEGIN {r}". Abort.\nPrint Assumptions {r}.\nGoal True. idtac "END {r}". Abort.\n'
    for r in reports))
shutil.copyfile(common,out/"checker.py")
shutil.copyfile(here/"run.py",out/"run.py")
sources = {str(f.relative_to(out)):hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(out.rglob("*")) if f.is_file()}
(out/"inventory.json").write_text(json.dumps(dict(pristine=baseline, roots=roots, reports=reports,
    candidate=candidate,upstream=pristine,sources=sources,original_paths=originals),sort_keys=True,indent=2)+"\n")
archive = out.with_suffix(".tar.gz")
with tarfile.open(archive,"w:gz") as t:
    for f in sorted(out.rglob("*")):
        if f.is_file():
            t.add(f,arcname=str(f.relative_to(out)))
print(f"{len(candidate)} candidate modules, {len(pristine)} pristine, {len(reports)} marked declarations")
print(archive, archive.stat().st_size, hashlib.sha256(archive.read_bytes()).hexdigest())
