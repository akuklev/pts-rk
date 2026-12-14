"""Reproduce the two evaluators on the registered Rocq build and the pinned OCaml."""
import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[3]
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("registered", type=Path, help="Dune build/default with Screen.vo")
args = cli.parse_args()
spec = importlib.util.spec_from_file_location("audit", here.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
work = Path(tempfile.mkdtemp(dir=repo/"_build", prefix="diagram-goals-bench."))
tools = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci/bin"
env = dict(os.environ, PATH=str(tools)+os.pathsep+os.environ["PATH"])
flags = audit.flags(audit.namespaces(repo, args.registered.resolve()))
for name in ("Benchmark.v", "safe.ml", "bench.ml"):
    shutil.copyfile(here/name, work/name)
with (work/"extraction.log").open("wb") as log:
    subprocess.run([tools/"rocq","compile","-q",*flags,"Benchmark.v"], cwd=work, env=env,
                   stdout=log, stderr=subprocess.STDOUT, check=True)
# Reject a silently unused extraction directive for arithmetic powers.
assert "Safe.power" in (work/"slice.ml").read_text()
subprocess.run([tools/"ocamlopt","safe.ml","slice.mli","slice.ml","bench.ml","-o","bench"],
               cwd=work, env=env, check=True)
subprocess.run(["python3",here/"run-benchmark.py",work/"bench"], cwd=work, check=True)
