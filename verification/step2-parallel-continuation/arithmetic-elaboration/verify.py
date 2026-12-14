"""Rebuild the pinned scheduled classifier formation on the project Linux worker."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import os
from pathlib import Path
import platform
import re
import shutil
import sys
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("work", type=Path, help="isolated directory under the existing Nov29 Linux cache pool")
parser.add_argument("source_roots", nargs="+", type=Path, help="directories containing the pinned .v files")
a = parser.parse_args()
work = a.work.resolve()
pool = work.parent
cache = pool / "nov29-pass.tXWo3ekb"
sys.path.insert(0, str(cache))
from shared import coherent, compile_unit, inspect, now, read, rel, save, sha, stage

here = Path(__file__).resolve().parent
plan = read(here / "sources.json")
start = now()
out = Path(tempfile.mkdtemp(prefix="joint-", dir=work))
print(out, flush=True)
logs = out / "logs"
src = out / "src"
logs.mkdir()
src.mkdir()
pins = read(cache / "handoff/pass-single-terminal-linux.json")["toolchain"]
assert platform.node() == pins["host"]
for name, entry in pins["executables"].items():
    assert sha(Path(shutil.which(name))) == entry["sha256"], name

mounts = [cache/"base", cache/"generations/build.v3p5xq0v/lib",
          pool/"nov29-principal-pass.9cq6mko_/src", pool/"step2-pass-product.Yu9YPQFe/src",
          pool/"step2-context-relabel.8U4AbKIs/check.ki0554oz/src",
          pool/"binder-transport.DiG4DkEx/audit.23ioavm1/src",
          pool/"public-lookup.Ch6szpAu/audit.pwszl230/src",
          pool/"variable-source.9Zz9jRUn/joint-82s4wy_w/src",src]
flags = [s for path in mounts for s in ("-Q", str(path), "")]
requires = re.compile(r"\bFrom\s+([\w.]+)\s+Require\s+(?:(?:Export|Import)\s+)?([\w\s]+)\.")
order = TopologicalSorter()
origins = {}
for unit, digest in plan.items():
    name = rel(unit, ".v")
    candidates = [d / name for d in a.source_roots]
    # The isolated interactive checks keep four individual modules at the root.
    if unit.startswith("SourceInduction."):
        candidates.append(work / name.name)
    path = next((p for p in candidates if p.is_file() and sha(p) == digest), None)
    if path is None:
        raise RuntimeError(f"Missing pinned source for {unit}: {digest}")
    target = src / name
    target.parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(path, target)
    origins[unit] = str(path)
    body = re.sub(r"\(\*.*?\*\)", "", target.read_text(), flags=re.S)
    deps = {f"{p}.{n}" for p, names in requires.findall(body) for n in names.split()}
    order.add(unit, *deps.intersection(plan))
save(out/"origins.json", origins)
save(out/"source-sha256.json", plan)

# Repeat the pristine Ranks build with an empty destination using the same
# archived source and compare the context to the pinned original transcript.
pristine = pool / "nov29-successive.6YXFxeDM/native-01"
old = pristine / "logs/pristine-check.log"
assert sha(old) == "32b615323d3e3a6e9f279b8c9ffd028c2208bec49d6c8015cda4502ea0e49130"
def footer(raw):
    assert raw.count(b"CONTEXT SUMMARY") == 1
    return raw[raw.index(b"CONTEXT SUMMARY"):]
build = out / "pristine-build"
stage(["dune","build","--root",str(pristine/"pristine"),"--cache","disabled","--build-dir",
       str(build),"-j","4","theories/Ranks.vo"],logs/"pristine-build.log",out)
stage(["rocq","check","-o","-bytecode-compiler","yes","-Q",str(build/"default/theories"),
       "PTSrk","PTSrk.Ranks"],logs/"pristine-check.log",out)
reference = footer((logs/"pristine-check.log").read_bytes())
assert reference == footer(old.read_bytes())
(out/"context.txt").write_bytes(reference)
order.prepare()
compiled = {}
pending = {}
with ThreadPoolExecutor(max_workers=3) as queue:
    while order.is_active():
        for n in order.get_ready():
            pending[queue.submit(compile_unit,n,src,flags,logs)] = n
        finished, _ = wait(pending, return_when=FIRST_COMPLETED)
        for job in finished:
            n = pending.pop(job)
            compiled[n] = job.result()
            assert compiled[n]["source_sha256"] == plan[n]
            order.done(n)
save(out/"compiled.json", compiled)
target = "ManuscriptArithmeticElaboration.FundedRoot"
declarations = out/"declarations.v"
declarations.write_text("""From ManuscriptArithmeticElaboration Require FundedRoot Funded ScheduledClassifier SourceGrade SourcePacket NumericFormation Classifier.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic.
Check SourceGrade.from_formation.
Check SourcePacket.parse.
Check NumericFormation.extend_row.
Check ScheduledClassifier.assemble.
Check (FundedRoot.closed : ElementaryArithmetic.derives nil FundedRoot.sentence).
Check FundedRoot.bounded_matrix.
Print Assumptions SourceGrade.from_formation.
Print Assumptions SourcePacket.parse.
Print Assumptions NumericFormation.extend_row.
Print Assumptions Classifier.from_packet.
Print Assumptions FundedRoot.closed.
""")
stage(["rocq","repl","-q","-batch",*flags,"-l",str(declarations)],logs/"endpoints.log",out)
assert (logs/"endpoints.log").read_bytes().count(b"Closed under the global context")==5
prior = {
    pool/"variable-source.9Zz9jRUn/joint-82s4wy_w/coverage.json":
        "040d0b7c26e8b812f0b37324208c934abbfa230dbc965ff7b620bca3307cf0db",
    pool/"step2-pass-product.Yu9YPQFe/audit.lest03k1/kernel.json":
        "eb70bb8eb899f79bc30cb7f15c6680ce87e617037fe10eb6eddcfc427110e9e8",
    cache/"matched-body.06jf4mfa/kernel-author.json":
        "1f090978601f81da7b21ff3d7cc0d24f34753129deafc19b708fa6a795e0d931",
}
known = {}
for path, digest in prior.items():
    assert sha(path)==digest
    for n, row in read(path).items():
        known.setdefault(n,set()).add(row["sha256"])
def kernel(label, names):
    cmd = ["rocq","check","-o","-bytecode-compiler","yes",*flags,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"]
    for name in names:
        cmd.extend(["-norec",name])
    log = logs/(label+".log")
    stage(cmd,log,out)
    raw=log.read_bytes()
    assert b"Modules were successfully checked" in raw and footer(raw)==reference
    checked=set(re.findall(r"^Checking library: (\S+)",raw.decode(),re.M))
    assert set(names)<=checked
    rows=inspect([Path(p) for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.",raw.decode(),re.M)])
    coherent(rows)
    return checked, rows
checked, rows=kernel("kernel",sorted(plan))
missing=sorted(n for n,r in rows.items() if n not in checked and r["sha256"] not in known.get(n,()))
if missing:
    checked, rows=kernel("kernel-supplement",sorted(plan)+missing)
for n,r in rows.items():
    assert n in checked or r["sha256"] in known.get(n,()),n
for n in plan:
    assert rows[n]["sha256"]==compiled[n]["sha256"]
save(out/"coverage.json",{n:dict(sha256=r["sha256"],checked=n in checked) for n,r in rows.items()})
save(out/"result.json",dict(start=start,end=now(),root=target,concrete_theorem=target+".closed",
    local_modules=sum(n.startswith("ManuscriptArithmeticElaboration.") for n in plan),compiled=len(plan),
    closed_reports=sum(len(x["reports"]) for x in compiled.values()),endpoint_reports=5,supplemental=missing,
    loaded=len(rows),directly_checked=len(checked),matched_prior=len(rows)-len(checked),uncovered=0,
    toolchain=pins,pristine_log=str(old),pristine_sha256=sha(old),context_sha256=sha(out/"context.txt"),
    prior={str(p):v for p,v in prior.items()},sources_sha256=sha(out/"source-sha256.json"),
    driver_sha256=sha(Path(__file__)),coverage_sha256=sha(out/"coverage.json"),directory=str(out)))
print("PASS", read(out/"result.json")["closed_reports"], "closed reports,",len(rows),"objects", flush=True)
