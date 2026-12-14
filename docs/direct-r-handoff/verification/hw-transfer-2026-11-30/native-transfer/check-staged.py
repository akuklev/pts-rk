"""Check the source-only staging tree in an empty directory using the active switch."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("staged", type=Path)
parser.add_argument("fresh", type=Path)
parser.add_argument("-j", type=int, default=4)
args = parser.parse_args()
fresh = args.fresh.resolve()
fresh.mkdir(parents=True, exist_ok=False)
receipt = json.loads((here/"receipt.json").read_text())
manifest = here/"staged.sha256"
assert hashlib.sha256(manifest.read_bytes()).hexdigest() == receipt["staged_manifest_sha256"]
modules = set()
for line in manifest.read_text().splitlines():
    expected, path = line.split("  ", 1)
    data = (args.staged/path).read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("Source digest mismatch for "+path)
    dst = fresh/path
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(data)
    if path.endswith(".v") and "/" in path:
        modules.add(path[:-2].replace("/","."))

def run(stage, cmd):
    log = fresh/(stage+".log")
    now = lambda: datetime.now(timezone.utc).isoformat()
    start = now()
    with log.open("w") as out:
        process = subprocess.run(cmd,cwd=fresh,stdout=out,stderr=subprocess.STDOUT)
    row = dict(stage=stage, argv=cmd, start=start, end=now(), exit=process.returncode,
               log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
    with (fresh/"commands.jsonl").open("a") as out:
        print(json.dumps(row),file=out)
    print(stage,process.returncode,flush=True)
    if process.returncode:
        raise SystemExit(log.read_text()[-3000:])
    return log.read_text()

run("version",["rocq","--version"])
run("ocaml",["ocamlc","-version"])
run("dune",["dune","--version"])
dune = ["dune","build","--root",str(fresh),"--cache=disabled","--no-buffer","--display=short","-j",str(args.j)]
roots = receipt["root_modules"]
run("names",dune+["NTCompat/Names.vo"])
run("build",dune+[r.replace(".","/")+".vo" for r in roots])
load = [x for p in sorted(fresh.glob("*/dune")) for x in ("-Q",str(fresh/"_build/default"/p.parent.name),p.parent.name)]
report = run("assumptions",["rocq","compile","-q",*load,"Audit.v"])
assert report.count("Closed under the global context") == receipt["closed_claim_count"]
report = run("kernel",["rocq","check","-bytecode-compiler","yes","-o",*load,*roots])
checked = set(re.findall(r"^Checking library: (.+)$",report,re.M))
assert "Modules were successfully checked" in report and modules <= checked
assert report.split("CONTEXT SUMMARY",1)[1].strip() == receipt["pristine_context"]
print(f"{len(modules)} staged modules, {len(checked)} recursively checked libraries",flush=True)
