"""Rebuild the finite axiom enumeration and packet model from verified sources."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import zipfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="fresh work directory")
parser.add_argument("--bundle", type=Path, default=repo / "_build/hw-nov30")
args = parser.parse_args()
out = args.output.resolve()
out.mkdir(parents=True)
tools = runpy.run_path(str(repo / "tools/check-step2-handoff.py"))
home = Path(os.getenv("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
switch = home / "opam" / os.getenv("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
env = dict(os.environ, PATH=f"{switch}/bin:{home}/bin:{os.environ['PATH']}",
           OPAM_SWITCH_PREFIX=str(switch), OCAMLPATH=str(switch/"lib"))
checks = tools["Checks"](out, env)
checks.run("rocq-version", ["rocq", "--version"], repo)
checks.run("dune-version", ["dune", "--version"], repo)
hw = args.bundle / "work/roots/repository/rocq"
with zipfile.ZipFile(args.bundle / "hw.zip") as bundle:
    index = {row["path"]: row["sha256"] for row in map(json.loads, bundle.read("index/files.jsonl").splitlines())}
modules = {
    "Hw": (hw, "Stdlib", ["BinaryCodec", "SyntaxCodec", "Syntax", "Hilbert", "Theories", "HSetoidSemantics"]),
    "AppendixA": (here.parent / "finite-models", "Stdlib Hw", ["FiniteCodes", "FiniteModel"]),
    "Fragments": (here, "Stdlib Hw AppendixA", ["CodedFragments", "LevelBoundary"])}
inputs = {}
for ns, (sources, deps, names) in modules.items():
    dest = out / ns
    dest.mkdir()
    for name in names:
        staged = dest / (name + ".v")
        staged.write_bytes((sources / staged.name).read_bytes())
        inputs[f"{ns}.{name}"] = tools["digest"](staged)
        if ns == "Hw":
            assert inputs[f"Hw.{name}"] == index["roots/repository/rocq/" + staged.name]
    (dest / "dune").write_text(f"(rocq.theory (name {ns}) (theories {deps}))\n")
(out / "dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
compile_log = checks.run("compile", ["dune", "build", "--root", out, "--cache=disabled", "--display=short",
                                    "--no-buffer", "Fragments/CodedFragments.vo", "Fragments/LevelBoundary.vo"], out)
build = out / "_build/default"
load = [arg for ns in modules for arg in ("-Q", build / ns, ns)]
# Explicit reports are collected separately from Dune's parallel compiler output.
decls = ["enumerates", "effective_finite_fragment", "packet_model", "numeral_exact"]
(out / "Audit.v").write_text("From Fragments Require Import CodedFragments LevelBoundary.\n" +
                             "".join(f"Print Assumptions {name}.\n" for name in decls))
reports = checks.run("reports", ["rocq", "compile", "-q", *load, "Audit.v"], out)
assert reports.read_text().count("Closed under the global context") == len(decls)
footers, counts = [], {}
for label, roots in [("baseline", ["Hw.HSetoidSemantics", "Hw.SyntaxCodec"]), ("fragment", ["Fragments.CodedFragments", "Fragments.LevelBoundary"])]:
    log = checks.run(label, ["rocq", "check", "-bytecode-compiler", "yes", "-o", *load, *roots], out)
    raw = log.read_text()
    assert "Modules were successfully checked" in raw
    footers.append(raw.split("CONTEXT SUMMARY", 1)[1].strip())
    seen = set(re.findall(r"^Checking library: (\S+)$", raw, re.M))
    assert set(roots) <= seen
    counts[label] = len(seen)
assert footers[0] == footers[1]
tools["write_json"](out / "result.json", dict(sources=inputs, declarations=decls,
    libraries=counts, matches_unmodified_hw=True, context=footers[1]))
