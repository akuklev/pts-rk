"""Recompute counts in fresh scratch against the accepted formula build and the shipped Hw sources."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
art = repo/"docs/direct-r-handoff/verification/hw-transfer-2026-11-30"
baseline = json.loads((art/"formula/result.json").read_text())
default = Path(baseline["stages"]["adapter-kernel"]["cwd"]).parent/"adapter-build/default"
objects = Path(os.getenv("FORMULA_OBJECTS",default)).resolve()
work = Path(tempfile.mkdtemp(prefix="footprint-",dir=sys.argv[1] if len(sys.argv)>1 else repo/"_build"))
hw = repo/"_build/hw-nov30/work/roots/repository"
sample = repo/"_build/hw-nov30/example01"
prefix = Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci"
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", ROCQLIB=str(prefix/"lib/coq"),
    ROCQRUNTIMELIB=str(prefix/"lib/rocq-runtime"), OCAMLPATH=str(prefix/"lib"))
paths = ["-R",prefix/"lib/coq/theories","Corelib","-Q",prefix/"lib/coq/user-contrib/Stdlib","Stdlib",
         "-Q",prefix/"lib/coq/user-contrib/Equations","Equations"]
for n in ["Hw","PTSHw","PTSrk","PTSrk.SelfConsistency","PTSrk.NormalizationComplexity"]:
    paths.extend(["-Q",objects/n,n])
paths.extend(["-Q",work,"Footprint"])
sources = ["CensusInput.v","CensusControl.v","dag.ml","dump.ml","templates.ml","controls.ml","fixture.dag","count.py"]
for n in sources: shutil.copyfile(here/n,work/n)
for n in ["hw_checker.ml","certificate_io.ml"]: shutil.copyfile(hw/"ocaml"/n,work/n)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
stages = []
def run(name,cmd,output=None):
    cmd = list(map(str,cmd))
    log=work/(name+".log"); start=utc()
    print(name,flush=True)
    with log.open("wb") as err:
        if output:
            with (work/output).open("wb") as out:
                done=subprocess.run(cmd,cwd=work,env=env,stdout=out,stderr=err,timeout=45)
        else: done=subprocess.run(cmd,cwd=work,env=env,stdout=err,stderr=subprocess.STDOUT,timeout=45)
    stages.append(dict(stage=name,cmd=cmd,start=start,end=utc(),exit=done.returncode,log_sha256=sha(log),
                       output=output,output_sha256=sha(work/output) if output else None))
    (work/"stages.json").write_text(json.dumps(stages,indent=2)+"\n")
    done.check_returncode()
print(work,flush=True)
run("toolchain",["rocq","--version"])
run("ocaml",["ocamlopt","-version"])
run("python",[sys.executable,"-V"])
run("extract",["rocq","compile","-q",*paths,"CensusInput.v"])
run("fixture-compile",["rocq","compile","-q",*paths,"CensusControl.v"])
run("fixture-kernel",["rocq","check","-bytecode-compiler","yes",*paths,"-norec","Footprint.CensusControl"])
run("build-trace",["ocamlopt","-w","-a","-o","trace","dag.ml","input.mli","input.ml","dump.ml"])
run("trace",["./trace"],"trace.dag")
run("build-templates",["ocamlopt","-w","-a","-o","profiles","hw_checker.ml","templates.ml"])
run("templates",["./profiles"],"templates.dag")
run("build-controls",["ocamlopt","-w","-a","-o","controls","hw_checker.cmx","certificate_io.ml","controls.ml"])
run("controls",["./controls",sample/"EA.proof",sample/"H.proof"],"controls.out")
run("count",[sys.executable,"count.py",sample],"counts.json")
# Pin the input definition sources and the objects used for the literal guard.
pins=[here/"run.py",*(here/n for n in sources),art/"formula/result.json", hw/"ocaml/codec_cli.ml",
    hw/"ocaml/translation_cli.ml",hw/"ocaml/checker_cli.ml",hw/"ocaml/hw_checker.ml",hw/"ocaml/certificate_io.ml",
    *(sample/n for n in ["phi","DoubleS","Nat0","EA.proof","H.proof","hashes.json","commands.json"]),
    *(hw/"rocq"/(n+".v") for n in ["Syntax","EAInterpretation","FullNATInterpretation","RelationalInterpretation",
        "SyntaxCodec","ProofCode","BinaryCodec","Hilbert","ArithmeticGraphs","TraceFormulas"]),
    *(objects/"PTSHw"/(n+ext) for n in ["HWFormulaCodec","HWFormulaC","HWFormulaSize"] for ext in [".v",".vo"]),
    *(objects/"PTSrk.SelfConsistency"/(n+ext) for n in ["ArithmeticTraceSyntax","ArithmeticTermGraphs",
      "ArithmeticClauseFormula","ArithmeticProgramTrace","ArithmeticCheckerArithmetization","ArithmeticCheckerRules",
      "ArithmeticCheckerProgram","ArithmeticTableDigits","ArithmeticTreeCodes","ElementaryArithmeticSyntax"] for ext in [".v",".vo"])]
receipt=dict(status="passed",work=str(work),head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=repo,text=True).strip(),
    counts_sha256=sha(work/"counts.json"),inputs={str(p):sha(p) for p in pins},stage_manifest_sha256=sha(work/"stages.json"),
    command_timeout_seconds=45,fixture_reports=(work/"fixture-compile.log").read_text().count("Closed under the global context"))
assert receipt["fixture_reports"]==2
(work/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("PASS",work,flush=True)
