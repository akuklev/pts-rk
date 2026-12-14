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
cli.add_argument("registered", type=Path, help="Dune build/default with SharedLedger.vo")
args = cli.parse_args()
spec = importlib.util.spec_from_file_location("audit", here.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
work = Path(tempfile.mkdtemp(dir=repo/"_build", prefix="shared-ledger-bench."))
tools = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci/bin"
env = dict(os.environ, PATH=str(tools)+os.pathsep+os.environ["PATH"])
flags = audit.flags(audit.namespaces(repo, args.registered.resolve()))
for name in ("Benchmark.v", "bench.ml"):
    shutil.copyfile(here/name, work/name)
with (work/"extraction.log").open("wb") as log:
    subprocess.run([tools/"rocq","compile","-q",*flags,"Benchmark.v"], cwd=work, env=env,
                   stdout=log, stderr=subprocess.STDOUT, check=True)
subprocess.run([tools/"ocamlopt","ledger_bench.mli","ledger_bench.ml","bench.ml","-o","bench"],
               cwd=work, env=env, check=True)
subprocess.run([work/"bench"], cwd=work, check=True)
