"""Recompile the four raw guard units and check their kernels against a saved pristine context."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cache", type=Path, help="Warm Dune build directory with compiled dependencies")
parser.add_argument("pristine", type=Path, help="Pristine upstream rocq check -o log")
parser.add_argument("--rocq", default="rocq")
args = parser.parse_args()
compiler = str(Path(shutil.which(args.rocq)).resolve())
source = Path(__file__).resolve().parents[1]
repo = next(path for path in source.parents if (path / "dune-project").is_file())
build = args.cache.resolve() / "default"
pristine = args.pristine.resolve()
out = Path(tempfile.mkdtemp(prefix="compact-raw-focused.", dir=repo / "_build"))
print(out, flush=True)
modules = ["Bank", "Numbers", "Typed", "Guard"]
flags = []
for dune in sorted((repo / "theories").rglob("dune"), key=lambda p: (len(p.parts), str(p))):
    match = re.search(r"\(rocq\.theory\s+\(name\s+([^ )]+)\)", dune.read_text())
    path = build / dune.parent.relative_to(repo)
    if match and match[1] != "ManuscriptCompactRaw" and path.is_dir():
        flags.extend(["-Q", str(path), match[1]])
flags.extend(["-Q", str(out), "ManuscriptCompactRaw"])
env = dict(os.environ, PATH=str(Path(compiler).parent) + ":" + os.environ["PATH"])
manifest = {}


def run(name, argv):
    log = out / (name + ".log")
    start = time.time()
    with log.open("wb") as stream:
        result = subprocess.run(argv, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=300)
    manifest[name] = dict(argv=argv, start=start, end=time.time(), exit=result.returncode)
    (out / "commands.json").write_text(json.dumps(manifest, indent=2) + "\n")
    if result.returncode:
        raise RuntimeError(log.read_text()[-2400:])
    print(name, flush=True)
    return log.read_text()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def context(log):
    return "CONTEXT SUMMARY" + log.split("CONTEXT SUMMARY", 1)[1]


version = run("version", [compiler, "--version"]).strip()
counts = {}
for unit in modules:
    filename = unit + ".v"
    shutil.copyfile(source / filename, out / filename)
    log = run(unit, [compiler, "compile", "-q", *flags, filename])
    counts[unit] = log.splitlines().count("Closed under the global context")
    assert counts[unit] == (out / filename).read_text().count("Print Assumptions "), unit
direct = ["Corelib.ssr.ssrunder", "Stdlib.Arith.PeanoNat"] + ["ManuscriptCompactRaw." + m for m in modules]
log = run("kernel", [compiler, "check", "-o", "-bytecode-compiler", "yes", *flags,
                      *(arg for unit in direct for arg in ("-norec", unit))])
assert "Modules were successfully checked" in log
assert context(log) == context(pristine.read_text())
(out / "pristine-context.txt").write_text(context(log))
receipt = dict(version=version, mode="focused kernel check over existing Dune dependency objects",
               direct=direct, closed_reports=counts, source_sha256={m: digest(out / (m+".v")) for m in modules},
               object_sha256={m: digest(out / (m+".vo")) for m in modules},
               pristine=str(pristine), pristine_sha256=digest(pristine), same_context=True,
               kernel_log_sha256=digest(out / "kernel.log"), exit={k:v["exit"] for k,v in manifest.items()})
(out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
