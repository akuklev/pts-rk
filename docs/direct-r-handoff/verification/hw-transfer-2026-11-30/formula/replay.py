"""Rebuild the formula adapter's source closure in private Dune projects."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import runpy

repo = Path(__file__).resolve().parents[5]
audit = runpy.run_path(str(repo / "tools/check-step2-handoff.py"))
digest = audit["digest"]
write_json = audit["write_json"]

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("scratch", type=Path, help="new absolute build and evidence directory")
parser.add_argument("--hw", type=Path, default=repo / "_build/hw-nov30/work/roots/repository/rocq")
args = parser.parse_args()
work = args.scratch.resolve()
work.mkdir(parents=True)
home = Path(os.getenv("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
switch = os.getenv("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
prefix = home / "opam" / switch
env = dict(os.environ, PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",
           OPAMROOT=str(home / "opam"), OPAMSWITCH=switch, OPAM_SWITCH_PREFIX=str(prefix),
           OCAMLPATH=str(prefix / "lib"), ROCQLIB=str(prefix / "lib/coq"),
           ROCQRUNTIMELIB=str(prefix / "lib/rocq-runtime"))
checks = audit["Checks"](work, env)
pinned = audit["PINNED"]
versions = checks.run("versions", ["opam", "list", "--installed", "--color=never",
                      "--columns=name,version", "--short", *pinned], repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in pinned) == pinned
checks.run("rocq-version", ["rocq", "--version"], repo)
checks.run("revision", ["git", "rev-parse", "HEAD"], repo)
_, pristine = audit["snapshot"](checks, repo, audit["BASELINE"], "pristine", ["dune-project", "theories"])

roots = {"Hw": args.hw.resolve(), "PTSHw": repo / "theories/self_consistency/hw_transfer",
         "PTSrk": repo / "theories", "PTSrk.SelfConsistency": repo / "theories/self_consistency",
         "PTSrk.NormalizationComplexity": repo / "theories/NormalizationComplexity",
         "PTSrk.Combinatory": repo / "theories/CombinatoryLogic-rk",
         "Interpretation_of_R": repo / "theories/Interpretation_of_R"}
project = work / "adapter"
sources = {}
edges = {}
def stage(lib, name):
    key = f"{lib}.{name}"
    if key in sources:
        return
    path = Path(*name.split(".")).with_suffix(".v")
    src = roots[lib] / path
    dst = project / lib / path
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(src.read_bytes())
    sources[key] = {"input": str(src), "sha256": digest(dst)}
    deps = edges.setdefault(lib, set())
    contents = re.sub(r"\(\*.*?\*\)", "", dst.read_text(), flags=re.S)
    for m in re.finditer(r"(?:From\s+([\w.]+)\s+)?Require\s+(?:(?:Import|Export)\s+)?(?:-\(notations\)\s+)?([\w.\s]+?)\.(?=\s|$)", contents):
        for item in m[2].split():
            entry = ".".join(filter(None, (m[1], item)))
            dep, _, module = entry.rpartition(".")
            if dep.startswith("Hw."):
                dep, module = "Hw", entry[3:]
            if not dep and (roots[lib] / (module + ".v")).exists():
                dep = lib
            if dep in roots:
                if dep != lib:
                    deps.add(dep)
                stage(dep, module)

modules = ["HWFormulaCodec", "HWFormulaC", "HWFormulaAlignment", "HWFormulaSize"]
reports = []
document = ["From PTSHw Require " + " ".join(modules) + "."]
for mod in modules:
    stage("PTSHw", mod)
    for name in re.findall(r"^Print Assumptions (\w+)\.", (roots["PTSHw"] / (mod + ".v")).read_text(), re.M):
        theorem = mod + "." + name
        reports.append(theorem)
        document += [f'Goal True. idtac "BEGIN {theorem}". Abort.', f"Print Assumptions {theorem}.",
                     f'Goal True. idtac "END {theorem}". Abort.']
(project / "PTSHw/HWFormulaAudit.v").write_text("\n".join(document) + "\n")
for lib, deps in edges.items():
    stanza = f"(rocq.theory (name {lib}) (theories Stdlib Ltac2 Equations {' '.join(sorted(deps))}))\n"
    (project / lib / "dune").write_text(("(include_subdirs qualified)\n" if lib == "Hw" else "") + stanza)
(project / "dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
write_json(work / "sources.json", sources)

def verify(label, source, target, root, paths):
    build = work / (label + "-build")
    log = checks.run(label + "-compile", ["dune", "build", "--root", source, "--build-dir", build,
                     "--cache=disabled", "--display=short", "--no-buffer", "-j", "6", target], source)
    if label == "adapter":
        audit["coverage"](log, reports)
    default = build / "default"
    objects = audit["source_map"](source, build)
    write_json(work / (label + "-objects.json"), objects)
    load = [arg for directory, lib in paths for arg in ("-Q", default / directory, lib)]
    kernel = checks.run(label + "-kernel", ["rocq", "check", "-o", "-bytecode-compiler", "yes", *load, root], source)
    raw = kernel.read_text()
    checked = set(re.findall(r"^Checking library: (\S+)\s*$", raw, re.M))
    expected = set()
    for directory, lib in paths:
        for obj in (default / directory).rglob("*.vo"):
            expected.add(lib + "." + ".".join(obj.relative_to(default / directory).with_suffix("").parts))
    assert expected and expected <= checked, sorted(expected - checked)
    footer = raw[raw.index("CONTEXT SUMMARY"):]
    (work / (label + "-footer.txt")).write_text(footer)
    return len(objects), len(checked), footer

with ThreadPoolExecutor(max_workers=2) as pool:
    upstream = pool.submit(verify, "upstream", pristine, "theories/Ranks.vo", "PTSrk.Ranks", [("theories", "PTSrk")])
    current = pool.submit(verify, "adapter", project, "PTSHw/HWFormulaAudit.vo", "PTSHw.HWFormulaAudit",
                          [(lib, lib) for lib in edges])
    pub, baseline = current.result(), upstream.result()
assert pub[2] == baseline[2]
assert all(digest(Path(s["input"])) == s["sha256"] for s in sources.values())
write_json(work / "result.json", dict(status="passed", reports=reports, source_modules=len(sources),
           adapter_objects=pub[0], adapter_recursively_checked=pub[1], baseline=audit["BASELINE"],
           pristine_objects=baseline[0], pristine_recursively_checked=baseline[1], identical_context=True))
print((work / "result.json").read_text())
