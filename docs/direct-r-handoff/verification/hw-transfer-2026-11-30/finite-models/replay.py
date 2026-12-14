"""Fresh native Hw and Appendix A builds, assumption reports and recursive checks."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import zipfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
utils = runpy.run_path(str(repo / "tools/check-step2-handoff.py"))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("scratch", type=Path, help="new isolated build directory")
parser.add_argument("--bundle", type=Path, default=repo / "_build/hw-nov30",
                    help="directory containing hw.zip and the restored work tree")
args = parser.parse_args()
work = args.scratch.resolve()
work.mkdir(parents=True)
src = work / "src"
hw = args.bundle.resolve() / "work/roots/repository/rocq"
home = Path(os.getenv("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
switch = os.getenv("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
prefix = home / "opam" / switch
env = dict(os.environ, PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",
           OPAMROOT=str(home / "opam"), OPAMSWITCH=switch, OPAM_SWITCH_PREFIX=str(prefix),
           OCAMLPATH=str(prefix / "lib"), ROCQLIB=str(prefix / "lib/coq"),
           ROCQRUNTIMELIB=str(prefix / "lib/rocq-runtime"))
checks = utils["Checks"](work, env)
digest = utils["digest"]
save = utils["write_json"]
versions = checks.run("versions", ["opam", "list", "--installed", "--color=never",
                      "--columns=name,version", "--short", *utils["PINNED"]], repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in utils["PINNED"]) == utils["PINNED"]
checks.run("rocq-version", ["rocq", "--version"], repo)
checks.run("revision", ["git", "rev-parse", "HEAD"], repo)
modules = {"Hw": ["Syntax", "Hilbert", "Theories", "HSetoidSemantics"],
           "AppendixA": ["FiniteCodes", "FiniteModel"]}
inputs = {}
reports = []
for lib, names in modules.items():
    dest = src / lib
    dest.mkdir(parents=True)
    for mod in names:
        path = (hw if lib == "Hw" else here) / (mod + ".v")
        staged = dest / path.name
        staged.write_bytes(path.read_bytes())
        inputs[lib + "." + mod] = digest(staged)
        if lib == "AppendixA":
            reports.extend(mod + "." + name for name in re.findall(
                r"^Print Assumptions (\w+)\.", staged.read_text(), re.M))
    deps = "Stdlib" if lib == "Hw" else "Stdlib Hw"
    (dest / "dune").write_text(f"(rocq.theory (name {lib}) (theories {deps}))\n")
with zipfile.ZipFile(args.bundle / "hw.zip") as bundle:
    index = {r["path"]: r["sha256"] for r in map(json.loads, bundle.read("index/files.jsonl").splitlines())}
for mod in modules["Hw"]:
    assert inputs["Hw." + mod] == index[f"roots/repository/rocq/{mod}.v"]
save(work / "inputs.json", inputs)
(src / "dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
lines = ["From AppendixA Require FiniteCodes FiniteModel."]
for name in reports:
    lines.extend([f'Goal True. idtac "BEGIN {name}". Abort.', f'Print Assumptions {name}.',
                  f'Goal True. idtac "END {name}". Abort.'])
(src / "AppendixA/FiniteAudit.v").write_text("\n".join(lines) + "\n")
build = work / "build"
log = checks.run("compile", ["dune", "build", "--root", src, "--build-dir", build,
                 "--cache=disabled", "--display=short", "--no-buffer", "-j", "4",
                 "AppendixA/FiniteAudit.vo"], src)
utils["coverage"](log, reports)
save(work / "objects.json", utils["source_map"](src, build))
load = [a for ns in modules for a in ("-Q", build / "default" / ns, ns)]
footers = []
counts = {}
for label, root, expected in [
    ("native", "Hw.HSetoidSemantics", {"Hw." + n for n in modules["Hw"]}),
    ("appendix", "AppendixA.FiniteAudit", set(inputs) | {"AppendixA.FiniteAudit"})]:
    log = checks.run(label + "-kernel", ["rocq", "check", "-o", "-bytecode-compiler", "yes", *load, root], src)
    raw = log.read_text()
    seen = set(re.findall(r"^Checking library: (\S+)\s*$", raw, re.M))
    assert expected <= seen, sorted(expected - seen)
    counts[label] = len(seen)
    footer = raw[raw.index("CONTEXT SUMMARY"):]
    (work / (label + "-footer.txt")).write_text(footer)
    footers.append(footer)
assert footers[0] == footers[1]
assert all(inputs["AppendixA." + n] == digest(here / (n + ".v")) for n in modules["AppendixA"])
save(work / "result.json", dict(status="passed", reports=reports, local_sources=inputs,
     recursively_checked=counts, context_matches_native=True))
print((work / "result.json").read_text())
