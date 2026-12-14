"""Fresh pinned build and recursive kernel comparison for certificate prices."""
import argparse
import os
from pathlib import Path
import re
import runpy

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="new directory for sources, build and evidence")
out = parser.parse_args().output.resolve()
out.mkdir(parents=True)
here = Path(__file__).resolve().parent
repo = here.parents[3]
base = runpy.run_path(str(repo / "tools/check-step2-handoff.py"))
home = Path(os.environ.get("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
env = dict(os.environ, PATH=f"{home}/bin:{os.environ['PATH']}", OPAMROOT=str(home / "opam"),
           OPAMSWITCH=os.environ.get("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci"))
checks = base["Checks"](out, env)
run = checks.run
versions = run("pins", ["opam", "list", "--installed", "--short", "--columns=name,version",
                        *base["PINNED"]], repo).read_text()
assert dict(line.split() for line in versions.splitlines() if line.split()
            and line.split()[0] in base["PINNED"]) == base["PINNED"]
revision, src = base["snapshot"](checks, repo, base["BASELINE"], "upstream", ["dune-project", "theories"])
build = ["opam", "exec", "--", "dune", "build", "--cache=disabled", "--display=short", "--no-buffer", "-j", "6"]
run("pristine-build", build + ["--root", src, "--build-dir", out/"pristine", "theories/Ranks.vo"], src)
footer, pristine_count = base["kernel"](checks, "pristine", src, out/"pristine", "PTSrk.Ranks", ["PTSrk.Ranks"])
modules = sorted(here.glob("*.v"))
roots = ["ManuscriptElaborationCost." + path.stem for path in modules]
run("candidate-build", build + ["--root", repo, "--build-dir", out/"build",
    *(path.relative_to(repo).with_suffix(".vo") for path in modules)], repo)
theories = out/"build/default/theories"
step2 = theories/"self_consistency/manuscript_step2"
maps = [(theories,"PTSrk"), (theories/"NormalizationComplexity","PTSrk.NormalizationComplexity"),
        (theories/"self_consistency","PTSrk.SelfConsistency"), (step2/"constant_separation","PTSrk.FiniteObservations"),
        (step2/"weak_head","ManuscriptWeakHead"), (step2/"source_decoration","ManuscriptSourceDecoration"),
        (step2/here.name,"ManuscriptElaborationCost")]
flags = [item for path, name in maps for item in ("-Q", path, name)]
reports = [root + "." + name for root, module in zip(roots, modules)
           for name in re.findall(r"^Print Assumptions (\w+)\.", module.read_text(), re.M)]
v = out/"reports.v"
v.write_text("".join(f"Require {root}.\n" for root in roots) + "".join(
    f'Goal True. idtac "BEGIN {r}". Abort.\nPrint Assumptions {r}.\nGoal True. idtac "END {r}". Abort.\n'
    for r in reports))
log = run("reports", ["opam", "exec", "--", "rocq", "repl", "-batch", "-q", *flags, "-l", v], out).read_text()
for r in reports:
    assert re.search("BEGIN "+re.escape(r)+r"\s+Closed under the global context\s+END "+re.escape(r), log)
kernel = run("candidate-kernel", ["opam", "exec", "--", "rocq", "check", "-o", "-bytecode-compiler",
                                  "yes", *flags, *roots], out).read_bytes()
checked = set(re.findall(rb"^Checking library: (\S+)\s*$", kernel, re.M))
assert all(root.encode() in checked for root in roots)
assert b"Modules were successfully checked" in kernel and kernel[kernel.index(b"CONTEXT SUMMARY"):] == footer
base["write_json"](out/"objects.json", base["source_map"](repo, out/"build"))
base["write_json"](out/"result.json", dict(inventory_sha256=base["digest"](out/"objects.json"), pristine=revision, pristine_checked=pristine_count, checked=len(checked),
    context_matches=True, reports=reports, roots=roots, sources={p.name:base["digest"](p) for p in modules}))
