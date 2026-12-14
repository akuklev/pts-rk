"""Compose the independently staged native transfer and fixed-level R-to-PTS proof."""
import argparse
import hashlib
import json
from pathlib import Path
import os
import re
import runpy
import shutil

here = Path(__file__).resolve().parent
repo = here.parents[4]
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("native", type=Path, help="completed native-transfer/replay.py output")
cli.add_argument("finite", type=Path, help="robinson-fragments/replay.py --pts output")
cli.add_argument("output", type=Path, help="fresh combined source build directory")
args = cli.parse_args()
work = args.output.resolve()
work.mkdir(parents=True)
native, finite = args.native.resolve(), args.finite.resolve()
baseline = json.loads((native / "evidence/acceptance.json").read_text())
assert baseline["context_matches"]
finite_hashes = json.loads((finite / "inputs.json").read_text())
native_hashes = json.loads((native / "evidence/inputs.json").read_text())
utils = runpy.run_path(str(repo / "tools/check-step2-handoff.py"))
env = dict(os.environ)
home = Path(env.get("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
switch = home / "opam" / env.get("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
env.update(PATH=f"{switch}/bin:{home}/bin:{env['PATH']}", OPAM_SWITCH_PREFIX=str(switch),
           OCAMLPATH=str(switch/"lib"))
checks = utils["Checks"](work,env)
sha = utils["digest"]
namespaces = set()
for src in [native, finite / "src"]:
    for dune in sorted(src.glob("*/dune")):
        lib = dune.parent.name
        namespaces.add(lib)
        dest = work / lib
        dest.mkdir(exist_ok=True)
        if not (dest / "dune").exists():
            shutil.copyfile(dune, dest / "dune")
        for p in sorted(dune.parent.rglob("*.v")):
            rel = p.relative_to(dune.parent)
            name = lib + "." + ".".join(rel.with_suffix("").parts)
            # The independent staged builds contain generated audit modules.
            if src == native and name not in native_hashes: continue
            if src != native and name not in finite_hashes: continue
            h = sha(p)
            if src == native: assert h == native_hashes[name]["compiled_source"], name
            else: assert h == finite_hashes[name], name
            q = dest / rel
            q.parent.mkdir(parents=True, exist_ok=True)
            if q.exists(): assert h == sha(q), name
            else: shutil.copyfile(p,q)
level = work / "AtLevel"
level.mkdir()
shutil.copyfile(here / "AtFiniteLevel.v", level / "AtFiniteLevel.v")
(level / "dune").write_text("(rocq.theory (name AtLevel) (theories Stdlib Equations PTSrk PTSrk.SelfConsistency Hw Interpretation_of_R.functional NativeTransfer Robinson))\n")
namespaces.add("AtLevel")
shutil.copyfile(native / "dune-project", work / "dune-project")
dune = ["dune","build","--root",work,"--no-buffer","--display=short","--cache=disabled","-j","6"]
checks.run("version", ["rocq","--version"], work)
checks.run("compat", [*dune,"NTCompat/Names.vo"], work)
checks.run("build", [*dune,"AtLevel/AtFiniteLevel.vo"], work)
load = [a for ns in sorted(namespaces) for a in ("-Q",work / "_build/default" / ns,ns)]
(work / "Audit.v").write_text("From AtLevel Require Import AtFiniteLevel.\nPrint Assumptions step2_at_finite_level.\n")
report=checks.run("assumptions", ["rocq","compile","-q",*load,"Audit.v"], work)
assert report.read_text().count("Closed under the global context") == 1
kernel=checks.run("kernel", ["rocq","check","-o","-bytecode-compiler","yes",*load,"AtLevel.AtFiniteLevel"],work)
raw=kernel.read_text()
assert raw.split("CONTEXT SUMMARY",1)[1].strip()==baseline["pristine_context"]
assert "Modules were successfully checked" in raw
libs=set(re.findall(r"^Checking library: (\S+)$",raw,re.M))
assert {"Robinson.FinitePTS","NativeTransfer.PTSTransfer","AtLevel.AtFiniteLevel"} <= libs
utils["write_json"](work / "result.json",dict(kernel_libraries=len(libs),pristine_context_matches=True,
    source_sha256=sha(level/"AtFiniteLevel.v"),object_sha256=sha(work/"_build/default/AtLevel/AtFiniteLevel.vo"),
    finite_manifest_sha256=sha(finite/"inputs.json"),native_manifest_sha256=sha(native/"evidence/inputs.json")))
