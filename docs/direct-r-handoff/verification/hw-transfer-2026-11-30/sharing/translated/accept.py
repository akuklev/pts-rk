"""Bounded replay of the concrete target production, comparison and kernel check."""
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

here = Path(__file__).resolve().parent
audit = here.parents[1]
repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
work = Path(sys.argv[1]).resolve()
work.mkdir(parents=True)
hw = repo / "_build/hw-nov30/work/roots/repository"
native = repo / "_build/hw-nov30/native-transfer/fresh-2"
objects = native / "_build/default"
prefix = Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:"+os.environ["PATH"], OCAMLPATH=str(prefix/"lib"),
           ROCQLIB=str(prefix/"lib/coq"), ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"),
           PYTHONDONTWRITEBYTECODE="1")
inputs = [here/n for n in ("Target.v","Export.v","emit.py","crosscheck.py","check.ml","memo.py",
                            "accept.py","NAT0.dag.gz","DoubleS.dag.gz")]
inputs += [here.parent/n for n in ("dag.ml","receipt.json","encoded-C.cts.gz")]
inputs += [audit/"size"/n for n in ("counts.json","controls.tar.gz","replay/count.py")]
inputs += [objects/"Hw"/(n+".v") for n in ("Syntax","RelationalInterpretation","FullNATInterpretation",
                                         "EAInterpretation","HFullNatGraphs","SuperexponentialCut")]
inputs += [objects/"PTSHw"/(n+".v") for n in ("HWFormulaCodec","HWFormulaC")]
inputs += [objects/"PTSrk.SelfConsistency"/(n+".v") for n in
           ("ArithmeticCheckerArithmetization","ArithmeticCheckerRules","ArithmeticProgramTrace")]
inputs.append(hw/"ocaml/hw_checker.ml")

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def utc():
    return datetime.now(timezone.utc).isoformat()

start = time.monotonic()
receipt = dict(start=utc(), total_wall_limit_s=240, stage_wall_limit_s=90,
               inputs={str(p.relative_to(repo)):sha(p) for p in inputs}, stages=[])
def save():
    (work/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")

def run(name,cmd):
    cmd = list(map(str,cmd))
    log = work/(name+".log")
    row = dict(stage=name,command=cmd,start=utc())
    receipt["stages"].append(row)
    save()
    limit = min(90, 240-(time.monotonic()-start))
    assert limit>0
    with log.open("wb") as f:
        try:
            proc = subprocess.run(cmd,cwd=work,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=limit)
            row["exit"] = proc.returncode
        except subprocess.TimeoutExpired:
            row["timeout_seconds"] = limit
            raise
        finally:
            row.update(finish=utc(),log_sha256=sha(log))
            save()
    proc.check_returncode()
    print(name, "exit 0", flush=True)
    return log

for n in ("Target.v","Export.v","check.ml"):
    shutil.copyfile(here/n,work/n)
shutil.copyfile(here.parent/"dag.ml",work/"dag.ml")
shutil.copyfile(hw/"ocaml/hw_checker.ml",work/"hw_checker.ml")
with tarfile.open(audit/"size/controls.tar.gz") as tar:
    (work/"templates.dag").write_bytes(tar.extractfile("templates.dag").read())
assert sha(work/"templates.dag")=="1093c0a1baa0b8482a18388a71addb9bb726df3f6726ee8fddeac59f5704adbe"
assert sha(audit/"size/counts.json")=="8020a07387e0e2dacd492207dc52ef78e28988b17df3d86a17fefda4af2f48b9"
flags = []
for lib in ("Hw","PTSHw","PTSrk","PTSrk.SelfConsistency","PTSrk.NormalizationComplexity",
            "NativeTransfer","NTCompat","FOL","Undecidability","Bridge"):
    flags += ["-Q",objects/lib,lib]
flags += ["-Q",work,"Translated"]
receipt["versions"] = [run("rocq-version",["rocq","--version"]).read_text().strip(),
                       run("ocaml-version",["ocamlopt","-version"]).read_text().strip(),
                       sys.version]
emitted = json.loads(run("emit",[sys.executable,"-B",here/"emit.py",work]).read_text())
for mode in ("DoubleS","NAT0"):
    # Check the published gzip bytes against fresh generation, then use their
    # decompressed contents as input to both the census and the native oracle.
    raw = gzip.decompress((here/(mode+".dag.gz")).read_bytes())
    p = work/(mode+".dag")
    assert p.read_bytes()==raw
    p.write_bytes(raw)
    emitted[mode]["gzip_bytes"] = (here/(mode+".dag.gz")).stat().st_size
receipt["tables"] = emitted
cross = run("structural-census",[sys.executable,"-B",here/"crosscheck.py"])
receipt["anchors"] = json.loads(cross.read_text())
proof = run("compile",["rocq","compile","-q",*flags,"Target.v"])
assert proof.read_text().splitlines()==["Closed under the global context"]*2
run("extract",["rocq","compile","-q",*flags,"Export.v"])
run("memoize",[sys.executable,"-B",here/"memo.py"])
run("native-build",["ocamlopt","-o","check","hw_checker.ml","dag.ml","input.mli","input.ml",
                    "fold.mli","fold.ml","check.ml"])
receipt["oracle"] = run("native-roots",[work/"check"]).read_text().splitlines()
kernel = run("kernel",["rocq","check","-o","-bytecode-compiler","yes",*flags,"Translated.Target","Translated.Export"])
k = kernel.read_text()
def footer(s):
    return s[s.index("CONTEXT SUMMARY"):]
baseline = native/"evidence/pristine-kernel.log"
assert "Modules were successfully checked" in k and footer(k)==footer(baseline.read_text())
receipt.update(checked_libraries=k.count("Checking library: "),closed_reports=2,
               identical_pristine_footer_sha256=hashlib.sha256(footer(k).encode()).hexdigest(),
               outputs={n:sha(work/n) for n in ("Target.vo","Export.vo","input.ml","fold.ml","check")},
               finish=utc(),wall_seconds=round(time.monotonic()-start,3),status="PASS")
save()
print("PASS", work, flush=True)
