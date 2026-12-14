"""Bounded acceptance of the real NAT0 target in the existing proof-lines checker."""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from convert import ANCHOR, FORMULAS, ROOT, require

here = Path(__file__).resolve().parent
parent = here.parent
repo = parent.parents[4]
translated = parent.parent / "sharing/translated"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("scratch", type=Path, help="fresh output directory")
parser.add_argument("--parent-build", type=Path, default=repo/"_build/hw-nov30/proof-lines/accept")
args = parser.parse_args()
work = args.scratch.resolve()
work.mkdir(parents=True, exist_ok=False)
previous = args.parent_build.resolve()
switch = Path(os.getenv("DIRECT_R_LOCAL_HOME", Path.home()/".local/share/pts-rk-ci"))
switch = switch/"opam"/os.getenv("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
env = dict(os.environ, PATH=str(switch/"bin")+":"+os.environ["PATH"],
           ROCQLIB=str(switch/"lib/coq"), ROCQRUNTIMELIB=str(switch/"lib/rocq-runtime"),
           OCAMLPATH=str(switch/"lib"), OPAM_SWITCH_PREFIX=str(switch))
for k in list(env):
    if k.startswith("HW_CHECKER_MAX_"):
        del env[k]

def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()

def utc():
    return datetime.now(timezone.utc).isoformat()

start = time.monotonic()
receipt = dict(status="RUNNING",start=utc(),scratch=str(work),total_wall_limit_s=120,
               stage_wall_limit_s=45,inputs={},stages=[])
def save():
    (work/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
def run(stage, *command, expected=0, settings=None):
    cmd = list(map(str,command))
    remaining = 120 - (time.monotonic()-start)
    require(remaining > 0, "overall wall limit")
    r = dict(stage=stage,command=cmd,start=utc(),expected=expected)
    if settings:
        r["environment_override"] = settings
    log = work/(stage+".log")
    before = time.monotonic()
    with log.open("w") as out:
        try:
            proc = subprocess.run(cmd,cwd=work,env=env | (settings or {}),stdout=out,
                                  stderr=subprocess.STDOUT,timeout=min(45,remaining))
            r["exit"] = proc.returncode
        except subprocess.TimeoutExpired:
            r["exit"] = "timeout"
    r.update(finish=utc(),seconds=round(time.monotonic()-before,3),log_sha256=sha(log))
    receipt["stages"].append(r)
    save()
    print(stage, r["exit"], flush=True)
    if r["exit"] != expected:
        raise RuntimeError(log.read_text()[-3000:])
    return log.read_text()

def pin(path, expected=None):
    digest = sha(path)
    key = str(path.relative_to(repo)) if path.is_relative_to(repo) else str(path)
    receipt["inputs"][key] = digest
    if expected is not None:
        require(digest==expected, f"input mismatch: {key}")

def accept():
    target = translated/"NAT0.dag.gz"
    pin(translated/"receipt.json","7769fff6b37d42804e86c7629544af945dd6e6dc06a840459bcff158821e7c74")
    lineage = json.loads((translated/"receipt.json").read_text())
    require(lineage["status"]=="PASS" and lineage["anchors"]["NAT0"]["structural_sha256"]==ANCHOR,
            "native root lineage")
    pin(target,lineage["inputs"][str(target.relative_to(repo))])
    pin(parent/"acceptance.json")
    original = json.loads((parent/"acceptance.json").read_text())
    require(original["status"]=="PASS" and "PinnedReplay.pinned_agreement" in original["closed"],
            "original proof-lines acceptance")
    for rel, checksum in original["object_hashes"].items():
        if rel.startswith(("Hw/","ProofLines/")):
            pin(previous/rel,checksum)
    for name in ("FormulaTable","AxiomLookup","Replay","PinnedReplay"):
        pin(parent/(name+".v"),original["inputs"][name+".v"])
    for name in ("RootLanguage.v","identity.lines","convert.py","audit_readback.py","check.ml","run.py"):
        pin(here/name)
    pin(parent/"Extract.v",original["inputs"]["Extract.v"])
    pin(parent/"lines_cli.ml",original["inputs"]["lines_cli.ml"])
    pin(previous/"certificate_io.ml",original["inputs"]["Hw bundle/ocaml/certificate_io.ml"])
    shutil.copyfile(previous/"certificate_io.ml",work/"certificate_io.ml")
    for src in [here/"RootLanguage.v",parent/"Extract.v",here/"check.ml",parent/"lines_cli.ml"]:
        shutil.copyfile(src,work/src.name)
    reader, divider, _ = (work/"lines_cli.ml").read_text().partition("let check_files target proof =")
    require(divider and "let read_lines path =" in reader,"reader source layout")
    (work/"lines_reader.ml").write_text(reader)
    flags = ["-Q",previous/"Hw","Hw","-Q",previous/"ProofLines","ProofLines","-Q",work,"ActualTarget"]
    receipt["rocq"] = run("rocq-version","rocq","--version").strip()
    receipt["ocaml"] = run("ocaml-version","ocamlopt","-version").strip()
    log = run("language","rocq","compile","-q",*flags,"RootLanguage.v")
    require(log.splitlines()==["Closed under the global context"]*2,"assumptions")
    kernel = run("kernel","rocq","check","-bytecode-compiler","yes","-o",*flags,"ActualTarget.RootLanguage")
    require("Modules were successfully checked" in kernel and
            kernel.split("CONTEXT SUMMARY",1)[1].strip()==original["kernel_context"],"kernel context")
    receipt["recursive_libraries"] = kernel.count("\nChecking library: ")
    run("extract","rocq","compile","-q",*flags,"Extract.v")
    for name in ("hw_checker.ml","hw_checker.mli"):
        require(sha(work/name)==sha(previous/name),"extraction drift: "+name)
    run("link","ocamlopt","-o","actual-check","hw_checker.mli","hw_checker.ml","certificate_io.ml",
        "lines_reader.ml","check.ml")
    run("stock-link","ocamlopt","-o","proof-lines","hw_checker.cmx","certificate_io.cmx","lines_cli.ml")
    out = work/"NAT0.target"
    receipt["conversion"] = json.loads(run("convert",sys.executable,"-B",here/"convert.py",target,out))
    root = ROOT+1
    inspector = work/"actual-check"
    inspection = run("inspect",inspector,"inspect",out,"arena.rows").strip()
    require(inspection==f"root={root} formula_entries={FORMULAS} theory=TH original_formula_wf=true",
            "actual language bit")
    receipt["arena"] = json.loads(run("anchor",sys.executable,"-B",here/"audit_readback.py",target,work/"arena.rows"))
    require(receipt["arena"]["structural_sha256"]==ANCHOR, "arena anchor")
    receipt["arena"]["original_formula_wf_TH"] = True
    stress = run("stress",inspector,"stress",out,here/"identity.lines").splitlines()
    require(stress==["identity ACCEPT","same-certificate-at-P REJECT","MP-claiming-P REJECT","bare-P REJECT",
                     "proof_lines=5 proof_only_nodes=5"],"replay controls")
    receipt["stress"] = stress

    # Exercise the existing whole-file reader as well. Both targets contain
    # identical bindings, including I = Imp P P. Only the header root differs.
    identity = root+1
    text = out.read_bytes()
    require(text.endswith(b"))\n"),"target1 footer")
    prefix = text[:-3] + f"({identity} (imp {root} {root}))\n))\n".encode()
    p_path, i_path = work/"P-challenge.target",work/"identity.target"
    p_path.write_bytes(prefix)
    i_path.write_bytes(prefix.replace(f"target1 H {root} ".encode(),f"target1 H {identity} ".encode(),1))
    # Exact upper bound for this generated grammar: one List per '(' and
    # one Atom per non-parenthesis token; proof input is smaller.
    import re
    sexp_nodes = prefix.count(b"(") + sum(1 for _ in re.finditer(rb"[^()\s]+",prefix))
    limits = {"HW_CHECKER_MAX_FILE_BYTES":str(len(prefix)), "HW_CHECKER_MAX_NODES":str(sexp_nodes)}
    for label,path,code in (("stock-positive",i_path,0),("stock-negative",p_path,1)):
        output = run(label,work/"proof-lines","check",path,here/"identity.lines",expected=code,settings=limits)
        require(output.startswith("ACCEPT " if code==0 else "REJECT "),label)
    converted = work/"NAT0.target.gz"
    with converted.open("wb") as raw, gzip.GzipFile(fileobj=raw,filename="",mode="wb",mtime=0) as gz:
        gz.write(text)
    receipt["outputs"] = {p.name:dict(bytes=p.stat().st_size,sha256=sha(p)) for p in
        [out,converted,work/"arena.rows",i_path,p_path,work/"RootLanguage.vo",work/"hw_checker.ml",
         work/"hw_checker.mli",work/"lines_reader.ml",inspector,work/"proof-lines"]}
    receipt["wall_seconds"] = round(time.monotonic()-start,3)
    require(receipt["wall_seconds"]<=120,"overall wall limit")
    receipt.update(status="PASS",finish=utc())
    save()

try:
    accept()
except Exception as failure:
    receipt.update(status="FAIL",finish=utc(),failure=str(failure))
    save()
    raise
