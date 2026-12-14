"""Fresh proof build and kernel check against the audited transfer dependencies."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tarfile
import tempfile

repo = Path(__file__).resolve().parents[4]
here = Path(__file__).resolve().parent
prior = here.parent / "step3-rank-fragment" / "target"
spec = importlib.util.spec_from_file_location(
    "audit", here.parent / "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("transfer", type=Path, help="successful verify_target.py build directory")
args = parser.parse_args()
previous = json.loads((prior / "receipt.json").read_text())
assert json.loads((args.transfer / "receipt.json").read_text())["uncovered"] == 0
with tarfile.open(prior / "evidence.tar.gz") as arc:
    assert audit.digest(prior / "evidence.tar.gz") == previous["archive_sha256"]
    accepted = {v["object"] for v in json.load(arc.extractfile("coverage.json")).values()}
work = Path(tempfile.mkdtemp(dir=repo / "_build", prefix="finite-reflection-"))
print(work, flush=True)
fresh = work / "upstream"
fresh.mkdir()
audit.pristine(repo, fresh)
accepted.update(json.loads((fresh / "pristine.json").read_text())["objects"].values())
argv = json.loads((args.transfer / "RankFragmentTarget.Functional.json").read_text())["argv"]
rocq, flags = argv[0], argv[3:-1]
os.environ["OCAMLPATH"] = str(Path(rocq).parents[1] / "lib")
dest = work / "FiniteReflection"
dest.mkdir()
flags += ["-Q", str(dest), "FiniteReflection"]
maps = {Path(flags[i+1]): flags[i+2] for i in range(0,len(flags),3)}
sources = {}
roots = {"Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder"}
for unit in "Reading Inference Diagram Specialize Trace Witness Use".split():
    src = repo / "theories/self_consistency/hw_transfer/FiniteReflection" / (unit + ".v")
    local = dest / src.name
    shutil.copyfile(src, local)
    name = "FiniteReflection." + unit
    log = audit.run(work, name, [rocq, "compile", "-q", *flags, local], repo)
    count = src.read_text().count("Print Assumptions")
    assert log.read_text().count("Closed under the global context") == count
    sources[name] = dict(path=str(src.relative_to(repo)), sha256=audit.digest(local),
                         object=audit.digest(local.with_suffix(".vo")), reports=count)
    roots.add(name)
audit.write(work / "sources.json", sources)
for attempt in range(3):
    log = audit.run(work, "kernel" + str(attempt), [rocq, "check", "-bytecode-compiler", "yes",
        "-o", *flags, *(x for r in sorted(roots) for x in ("-norec", r))], repo)
    checked, objects, context = audit.parse_kernel(log)
    assert roots <= checked
    coverage = {audit.full_name(p, maps): dict(path=str(p), object=audit.digest(p)) for p in objects}
    assert len(coverage) == len(objects)
    missing = {n for n, v in coverage.items() if n not in checked and v["object"] not in accepted}
    if not missing:
        break
    roots |= missing
else:
    raise RuntimeError(missing)
assert context == (fresh / "pristine-context.txt").read_bytes()
for n, v in coverage.items():
    v["verification"] = "direct" if n in checked else "inherited-sha256"
audit.write(work / "coverage.json", coverage)
files = [*work.glob("*.json"), *work.glob("*.log"), *dest.glob("*.v"),
         *fresh.glob("*.json"), *fresh.glob("*.log"), fresh / "pristine-context.txt"]
archive = work / "evidence.tar.gz"
with tarfile.open(archive, "w:gz") as arc:
    for p in sorted(files):
        arc.add(p, arcname=str(p.relative_to(work)))
with tarfile.open(archive) as arc:
    for p in files:
        assert arc.extractfile(str(p.relative_to(work))).read() == p.read_bytes()
receipt = dict(units=len(sources), reports=sum(s["reports"] for s in sources.values()),
    loaded=len(objects), direct=len(checked), inherited=len(objects)-len(checked), uncovered=0,
    pristine=json.loads((fresh/"pristine.json").read_text())["libraries"],
    context=audit.digest(fresh/"pristine-context.txt"), archive_sha256=audit.digest(archive),
    verified_members=len(files))
audit.write(work / "receipt.json", receipt)
print(receipt, flush=True)
