"""Reproduce the two native experiments against the restored PTS/Hw checkers.
Argument is a successful verify.py directory. Expected probe rejections count
as success only after matching the specific checker/step-limit diagnostic.
"""
from pathlib import Path
import datetime, hashlib, json, os, shutil, subprocess, sys, tempfile
from template import translate

repo, src = Path.cwd(), Path(__file__).resolve().parent
audit = Path(sys.argv[1]).resolve()
assert json.loads((audit/"summary.json").read_text())["uncovered"] == 0
w = Path(tempfile.mkdtemp(prefix="run-", dir=audit.parent))
print(w,flush=True)
restored = repo/"_build/hw-nov30/work/roots/repository"
hw = repo/"_build/hw-nov30/proof-lines/actual-target-accept"
fixture = src.parent/"hw-transfer-2026-11-30"
rocq, *flags = json.loads((repo/"_build/finite-selection-dec3/zero-fresh/flags.json").read_text())
bin_dir = Path(rocq).parent
env = dict(os.environ,PATH=str(bin_dir)+":"+os.environ["PATH"],
           OCAMLPATH=str(w)+":"+str(bin_dir.parent/"lib"),
           HW_CHECKER_MAX_FILE_BYTES="7064297",HW_CHECKER_MAX_NODES="1655627")
commands = []
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def run(phase, cmd, *, cwd=w, code=0, expected="", extra=None):
    cmd=list(map(str,cmd))
    log=w/(phase+".log")
    start=datetime.datetime.now(datetime.timezone.utc).isoformat()
    with log.open("wb") as stream:
        r=subprocess.run(cmd,cwd=cwd,env={**env,**(extra or {})},timeout=90,stdout=stream,stderr=subprocess.STDOUT)
    commands.append(dict(phase=phase,argv=cmd,cwd=str(cwd),extra=extra,exit=r.returncode,start=start,
                         end=datetime.datetime.now(datetime.timezone.utc).isoformat(),log_sha256=sha(log)))
    (w/"commands.json").write_text(json.dumps(commands,indent=2))
    if r.returncode!=code or expected not in log.read_text(): raise RuntimeError(log)
target=hw/"NAT0.target"
assert sha(target)=="64941a0f10a25d1d27d35bce9cd7622653792543de8c083730ce2899715848ff"
shutil.copy(src/"candidates.ml",w)
run("compile-native",[bin_dir/"ocamlopt","-I",hw,"-o",w/"candidates",
                      *(hw/(m+".cmx") for m in ["hw_checker","certificate_io","lines_reader"]),"candidates.ml"])
example=restored/"examples/forward/h_successor_nonzero.sexp"
run("candidates",[w/"candidates",target,example,w/"hierarchy.dag"],expected="h_v depth=2 instances=1")
identity=fixture/"proof-lines/actual-target/identity.lines"
run("identity",[hw/"actual-check","stress",target,identity],expected="bare-P REJECT")
run("readback",[hw/"actual-check","inspect",target,w/"arena.rows"],expected="original_formula_wf=true")
for name,source in [("P",fixture/"sharing/translated/NAT0.dag.gz"),("HV",w/"hierarchy.dag")]:
    result=translate(source,w/(name+".template.gz"))
    assert ("V" in result["census"])==(name=="HV") and result["free_slots"]==0
    (w/(name+".json")).write_text(json.dumps(result,indent=2))
plugin=w/"hw_proof_producer"
plugin.mkdir()
ml=restored/"producer/proof_term_runtime.ml"
assert sha(ml)=="b5f37c36106d51a96205020a35d9dceb47b9172962bd80f8bcc8b5aa044eb1c5"
shutil.copy(ml,plugin)
shutil.copy(ml.parent/"hw_proof_producer/META",plugin)
run("compatibility",["patch","-i",src/"rocq92.patch"],cwd=plugin)
run("compile-plugin",[bin_dir/"ocamlfind","ocamlopt","-thread","-rectypes","-package",
                        "coq-core.vernac","-shared","-o","proof_term_runtime.cmxs",ml.name],cwd=plugin)
shutil.copy(src/"Inspect.v",w)
cmd=[rocq,"compile","-q",*flags,"-Q",audit,"ProofSpecific",w/"Inspect.v"]
for root,steps,depth in [("control",10000,4),("hierarchy",10000,4),
                         *(("ProofSpecific.Direct.deduction",s,d) for s,d in
                           [(1000000,5),(5000000,12),(100000000,1),(400000000,1)])]:
    stops = root.startswith("ProofSpecific.")
    expected = 'PRODUCER_STOP Failure("producer step limit reached")' if stops else {
        "control":"PRODUCER_HEAD ex_intro[4](O[0]())",
        "hierarchy":"PRODUCER_HEAD D_Gen[4](D_Gen[4](D_Ax[5]()))"}[root]
    run(root+"-"+str(steps),cmd,code=int(stops),expected=expected,
        extra=dict(HW_PRODUCER_ROOT=root,HW_PRODUCER_STEPS=str(steps),HW_PRODUCER_DEPTH=str(depth)))
files=[target,fixture/"sharing/translated/NAT0.dag.gz",example,ml,identity,
       hw/"actual-check",*(hw/(m+".ml") for m in ["hw_checker","certificate_io","lines_reader"]),
       ml.parent/"hw_proof_producer/META"]
(w/"inputs.json").write_text(json.dumps({str(p.relative_to(repo)):sha(p) for p in files},indent=2))
print("Completed all checks",flush=True)
