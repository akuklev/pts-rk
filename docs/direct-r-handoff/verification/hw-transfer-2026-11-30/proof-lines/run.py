"""Fresh build, recursive kernel checks and executable proof-line controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from zipfile import ZipFile

here = Path(__file__).resolve().parent
repo = here.parents[4]
hw_bundle = repo / "_build/hw-nov30"
upstream = hw_bundle / "work/roots/repository"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("scratch", type=Path, help="fresh output directory")
args = parser.parse_args()
work = args.scratch.resolve()
work.mkdir(parents=True, exist_ok=False)
switch = Path(os.environ.get("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
switch = switch / "opam" / os.environ.get("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
env = dict(os.environ, PATH=str(switch / "bin") + ":" + os.environ["PATH"],
           OCAMLPATH=str(switch / "lib"), OPAM_SWITCH_PREFIX=str(switch),
           ROCQLIB=str(switch / "lib/coq"), ROCQRUNTIMELIB=str(switch / "lib/rocq-runtime"))
records = []
inputs = {}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def run(stage, *args, expected=0):
    cmd = list(map(str, args))
    start = datetime.now(timezone.utc).isoformat()
    clock = time.monotonic()
    log = work / (stage + ".log")
    with log.open("w") as out:
        try:
            proc = subprocess.run(cmd, cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT,
                                  timeout=120)
            code = proc.returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    records.append(dict(stage=stage, command=cmd, cwd=str(work), start=start, end=datetime.now(timezone.utc).isoformat(),
                        seconds=round(time.monotonic()-clock, 3), exit=code, expected=expected, log_sha256=sha(log)))
    dump(work/"stages.json", records)
    print(stage, code, flush=True)
    if code != expected:
        raise RuntimeError(log.read_text()[-3000:])
    return log


hw = ["Syntax", "Hilbert", "Theories", "BinaryCodec", "SyntaxCodec", "ProofCode"]
roots = ["FormulaTable", "AxiomLookup", "Replay", "PinnedReplay", "Examples"]
with ZipFile(hw_bundle/"hw.zip") as bundle:
    index = {r["path"]: r["sha256"] for r in map(json.loads, bundle.open("index/files.jsonl"))}

def pinned(relative):
    path = upstream / relative
    digest = sha(path)
    if digest != index["roots/repository/"+relative]:
        raise ValueError("archive mismatch: "+relative)
    inputs["Hw bundle/"+relative] = digest
    return path


for ns in ("Hw", "ProofLines"):
    (work/ns).mkdir()
for name in hw:
    shutil.copyfile(pinned("rocq/"+name+".v"), work/"Hw"/(name+".v"))
for name in [*roots, "Extract"]:
    source = here/(name+".v")
    inputs[source.name] = sha(source)
    shutil.copyfile(source, work/"ProofLines"/source.name)
shutil.copyfile(pinned("ocaml/certificate_io.ml"), work/"certificate_io.ml")
shutil.copyfile(here/"lines_cli.ml", work/"lines_cli.ml")
for filename in ("lines_cli.ml", "sample.target", "sample.lines", "run.py"):
    inputs[filename] = sha(here/filename)

run("rocq-version", "rocq", "--version")
run("ocaml-version", "ocamlopt", "-version")
flags = ["-Q", str(work/"Hw"), "Hw", "-Q", str(work/"ProofLines"), "ProofLines"]
for ns, names in (("Hw",hw), ("ProofLines",[*roots,"Extract"])):
    for name in names:
        run("compile-"+name, "rocq","compile","-q",*flags,ns+"/"+name+".v")

declarations = []
for name in roots:
    src = (work/"ProofLines"/(name+".v")).read_text()
    declarations.extend(name+"."+n for n in re.findall(r"^(?:Lemma|Theorem|Example|Corollary) (\w+)",src,re.M))
audit = work/"Audit.v"
audit.write_text("From ProofLines Require Import "+" ".join(roots)+".\n"+
                 "".join("Print Assumptions "+n+".\n" for n in declarations))
log = run("assumptions","rocq","compile","-q",*flags,"Audit.v")
if log.read_text().splitlines() != ["Closed under the global context"]*len(declarations):
    raise ValueError("assumption audit differs")

def kernel(stage, libs):
    raw = run(stage,"rocq","check","-bytecode-compiler","yes","-o",*flags,*libs).read_text()
    checked = set(re.findall(r"^Checking library: (.+)$",raw,re.M))
    if not set(libs) <= checked or "Modules were successfully checked" not in raw:
        raise ValueError("incomplete recursive check")
    return len(checked), raw.split("CONTEXT SUMMARY",1)[1].strip()

baseline, pristine = kernel("pristine-hw", ["Hw.ProofCode"])
checked, context = kernel("kernel", ["ProofLines."+n for n in roots])
if context != pristine:
    raise ValueError("additional kernel context relative to original Hw")

run("link","ocamlopt","-o","proof-lines","hw_checker.mli","hw_checker.ml","certificate_io.ml","lines_cli.ml")
binary = work/"proof-lines"
hw_bin = upstream/"build/bin"
translator = pinned("build/bin/hw-translate")
pinned("build/bin/hw-checker")
sample_driver = here.parent/"sample/check.py"
inputs["sample/check.py"] = sha(sample_driver)
run("make-twelve-line-sample",sys.executable,sample_driver,hw_bin,switch/"bin/ocamlrun",work/"small")
sample = work/"small"
small_pins = json.loads((here.parent/"sample/hashes.json").read_text())
for name in ("H.proof","Nat0"):
    if sha(sample/name) != small_pins[name]["sha256"]:
        raise ValueError("sample mismatch: "+name)
phi = pinned("examples/forward/successor_nonzero.phi.sexp")
succ_proof = pinned("examples/forward/h_successor_nonzero.sexp")
run("successor-target","ocamlrun",translator,"nat-target","0",phi,"successor.nat0")
metrics = {}
for name, target, proof in (("sample",sample/"Nat0",sample/"H.proof"),
                            ("successor",work/"successor.nat0",succ_proof)):
    prefix, lines = work/(name+".target"), work/(name+".lines")
    run("pack-"+name,binary,"pack",target,proof,prefix,lines)
    result = run("check-"+name,binary,"check",prefix,lines).read_text().strip()
    run("compare-"+name,binary,"compare",prefix,lines,proof)
    metrics[name] = dict(result=result,prefix_bytes=prefix.stat().st_size,lines_bytes=lines.stat().st_size,
                         original_text_bytes=proof.stat().st_size,target_sha256=sha(target),proof_sha256=sha(proof))
for filename in ("sample.target","sample.lines"):
    if (work/filename).read_bytes() != (here/filename).read_bytes():
        raise ValueError("shared fixture mismatch: "+filename)
run("reject-crossed-target",binary,"check","sample.target","successor.lines",expected=1)
run("reject-other-literal",binary,"compare","sample.target","sample.lines",succ_proof,expected=1)

def mutate(name, old, new, expected):
    contents = (work/"sample.lines").read_text()
    if contents.count(old) != 1:
        raise ValueError("ambiguous mutation")
    (work/(name+".lines")).write_text(contents.replace(old,new))
    run("reject-"+name,binary,"check","sample.target",name+".lines",expected=expected)

mutate("reversed-mp","(mp 2 1)","(mp 1 2)",1)
mutate("self-reference","(gen 11)","(gen 12)",1)
mutate("unknown-schema-arg","(k 41 14)","(k 41 999)",1)
mutate("bad-tag","(eq_refl (var 2))","(h_num 0)",1)
mutate("prefix-overwrite","(49 (imp 41 42))","(48 (imp 41 42))",1)
mutate("bad-id","(mp 2 1)","(mp 0 1)",2)

depth = 2048
side, conclusion, root, axiom = (depth+i for i in (1,2,3,4))
nodes = ["(1 (leaf (eq (var 0) (var 0))))"]
nodes.extend(f"({i+1} (imp {i} {i}))" for i in range(1,side))
nodes.extend([f"({conclusion} (imp {side} 1))",f"({root} (all {conclusion}))"])
(work/"stress.target").write_text(f"(target1 H {root} ({' '.join(nodes)}))\n")
(work/"stress.lines").write_text(
    f"(lines1 (({axiom} (imp 1 {conclusion}))) ((1 (ax (eq_refl (var 0)))) "
    f"({axiom} (k 1 {side})) ({conclusion} (mp 2 1)) ({root} (gen 3))))\n")
metrics["stress"] = dict(depth=depth, result=run("stress",binary,"check","stress.target","stress.lines").read_text().strip(),
                         prefix_bytes=(work/"stress.target").stat().st_size,lines_bytes=(work/"stress.lines").stat().st_size)
dump(work/"result.json",dict(status="PASS",hw_modules=hw,roots=roots,closed=declarations,
    recursive_libraries=checked,pristine_hw_libraries=baseline,kernel_context=context,
    matches_pristine_hw=True,inputs=inputs,fixtures=metrics,versions=(work/"rocq-version.log").read_text().strip(),
    object_hashes={str(p.relative_to(work)):sha(p) for p in sorted(work.rglob("*.vo"))}))
