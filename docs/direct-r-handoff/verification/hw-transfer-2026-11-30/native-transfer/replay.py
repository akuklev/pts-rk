"""Build the native Hw transfer, concrete example and project application from source."""
import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
restored = repo / "_build/hw-nov30/work/roots/repository"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("fresh", type=Path)
parser.add_argument("-j", type=int, default=4)
args = parser.parse_args()
work = args.fresh.resolve()
work.mkdir(parents=True, exist_ok=False)
evidence = work / "evidence"
evidence.mkdir()

switch = Path(os.getenv("OPAM_SWITCH_PREFIX", str(Path.home()/".local/share/pts-rk-ci/opam/pts-rk-ci")))
env = dict(os.environ, PATH=str(switch/"bin")+":"+os.environ["PATH"],
           OPAM_SWITCH_PREFIX=str(switch), OCAMLPATH=str(switch/"lib"),
           ROCQLIB=str(switch/"lib/coq"), ROCQRUNTIMELIB=str(switch/"lib/rocq-runtime"))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write_json(name, data):
    (evidence/name).write_text(json.dumps(data, sort_keys=True, indent=2)+"\n")

def run(stage, cmd, cwd=work):
    log = evidence/(stage+".log")
    now = lambda: datetime.now(timezone.utc).isoformat()
    start = now()
    with log.open("w") as out:
        result = subprocess.run(list(map(str, cmd)), cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    row = dict(stage=stage, start=start, end=now(), cwd=str(cwd), argv=list(map(str,cmd)),
               exit=result.returncode, log_sha256=sha(log))
    with (evidence/"commands.jsonl").open("a") as out:
        print(json.dumps(row), file=out)
    print(stage, result.returncode, flush=True)
    if result.returncode:
        raise SystemExit(log.read_text()[-5000:])
    return log.read_text()

native = "Hw.CertifiedForwardTranslation"
demo = "Hw.ForwardTranslationTests"
application = "NativeTransfer.PTSTransfer"
targets = [native, demo, application]
roots = {
    "NativeTransfer": here, "NTCompat": here, "Bridge": here.parent/"cut-bridge",
    "PTSHw": repo/"theories/self_consistency/hw_transfer", "Hw": restored/"rocq",
    "PTSrk": repo/"theories", "PTSrk.NormalizationComplexity": repo/"theories/NormalizationComplexity",
    "PTSrk.SelfConsistency": repo/"theories/self_consistency",
    "FOL": restored/"third_party/fol/theories", "Undecidability": restored/"third_party/undecidability/theories",
}
with zipfile.ZipFile(repo/"_build/hw-nov30/hw.zip") as bundle:
    index = {row["path"]:row["sha256"] for row in map(json.loads,bundle.open("index/files.jsonl"))
             if row["path"].startswith(("roots/repository/rocq/","roots/repository/third_party/"))}

imports = re.compile(r"(?:From\s+([\w.]+)\s+)?Require\s+(?:Import\s+|Export\s+)?(?:-\(notations\)\s+)?([\w.\s]+?)\.(?=\s|$)")
inputs, libraries = {}, defaultdict(set)
def stage(lib, module):
    name = lib+"."+module
    if name in inputs:
        return
    path = Path(*module.split(".")).with_suffix(".v")
    src, dst = roots[lib]/path, work/lib/path
    digest = sha(src)
    if lib in ("Hw","FOL","Undecidability"):
        assert digest == index["roots/repository/"+str(src.relative_to(restored))], name
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(src.read_bytes())
    inputs[name] = dict(path=str(dst.relative_to(work)), source=digest)
    libraries[lib]
    if lib in ("FOL","Undecidability"):
        return
    text = re.sub(r"\(\*.*?\*\)", "", src.read_text(), flags=re.S)
    for prefix, names in imports.findall(text):
        for item in names.split():
            full = prefix+"."+item if prefix else item
            dep = next((k for k in sorted(roots,key=len,reverse=True) if full.startswith(k+".")), None)
            if dep:
                child = full[len(dep)+1:]
            elif "." not in full and (roots[lib]/(full+".v")).is_file():
                dep, child = lib, full
            else:
                continue
            if dep != lib:
                libraries[lib].add(dep)
            if dep not in ("FOL","Undecidability"):
                stage(dep, child)

for root in targets+["NTCompat.Names"]:
    stage(*root.rsplit(".",1))
for rel in (restored/"third_party/fol/BUILD_ORDER.txt").read_text().split():
    src = restored/rel
    lib = "FOL" if rel.startswith("third_party/fol/") else "Undecidability"
    stage(lib, ".".join(src.relative_to(roots[lib]).with_suffix("").parts))
libraries["FOL"].add("Undecidability")
libraries["Undecidability"].add("NTCompat")

# Every declaration, including its proof terminator, must match the archive.
proof = re.compile(rb"(\bProof\.)(.*?)(\b(?:Qed|Defined)\.)", re.S)
def outline(data):
    return proof.sub(rb"\1\3",data)

run("patch", ["patch","-p1","-i",here/"proof-tactics.patch"])
for name, row in inputs.items():
    p = work/row["path"]
    row["compiled_source"] = sha(p)
    if row["compiled_source"] != row["source"]:
        assert name.startswith("Hw.")
        assert outline(p.read_bytes()) == outline((roots["Hw"]/p.relative_to(work/"Hw")).read_bytes()), name
for name in targets:
    assert inputs[name]["source"] == inputs[name]["compiled_source"]
write_json("inputs.json",inputs)
for lib,deps in libraries.items():
    flags = "(flags (:standard -require-import NTCompat.Names)) " if lib=="Undecidability" else ""
    dirs = "(include_subdirs qualified)\n" if lib in ("Hw","FOL","Undecidability") else ""
    (work/lib/"dune").write_text(dirs+"(rocq.theory (name "+lib+") "+flags+"(theories Stdlib Ltac2 Equations "+" ".join(sorted(deps))+"))\n")
(work/"dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")

assert "version 9.2" in run("version",["rocq","--version"])
run("ocaml",["ocamlc","-version"])
run("dune",["dune","--version"])
write_json("binaries.json",{exe:sha(switch/"bin"/exe) for exe in ["rocq","rocqchk","dune","ocamlc"]})
buildcmd = ["dune","build","--root",work,"--cache=disabled","--display=short","--no-buffer","-j",args.j]
run("names",buildcmd+["NTCompat/Names.vo"])
run("build",buildcmd+[str(Path(inputs[r]["path"]).with_suffix(".vo")) for r in targets])

build = work/"_build/default"
load = [arg for lib in libraries for arg in ("-Q",build/lib,lib)]
claims = {
    native:["ea_h_double_superexp_conservation","translate_ea_2s_total","translate_ea_2s_sound"],
    demo:["forward_demo_full_nat_checked","forward_demo_2s_translates"],
    "Bridge.Step2Certificate":["step2_certificate","step2_code_checked"],
    application:["transfer_step2"],
}
audit = work/"Audit.v"
audit.write_text("Require "+" ".join(claims)+".\n"+"".join(
    f"Check {root}.{t}.\nPrint Assumptions {root}.{t}.\n"
    for root, names in claims.items() for t in names))
report=run("assumptions",["rocq","compile","-q",*load,audit])
assert report.count("Closed under the global context")==sum(map(len,claims.values()))
kernel = ["rocq","check","-bytecode-compiler","yes","-o"]
result=run("kernel",kernel+load+targets)
checked=set(re.findall(r"^Checking library: (.+)$",result,re.M))
assert set(targets+["Bridge.Step2Certificate"]) <= checked and "Modules were successfully checked" in result
rev="723cf2ec61c737ae82ba33d2e7db44f650122b0e"
pristine=work/"pristine"
pristine.mkdir()
run("pristine-export",["git","archive","--format=tar","-o",work/"pristine.tar",rev,"theories","dune-project"],repo)
run("pristine-extract",["tar","-xf",work/"pristine.tar","-C",pristine])
run("pristine-build",["dune","build","--root",pristine,"--cache=disabled","theories/Ranks.vo"],pristine)
up=run("pristine-kernel",kernel+["-Q",pristine/"_build/default/theories","PTSrk","PTSrk.Ranks"],pristine)
def footer(s):
    return s.split("CONTEXT SUMMARY",1)[1].strip()
write_json("acceptance.json",dict(root_modules=targets, closed_claims=claims, libraries=len(checked),
    context=footer(result), pristine_context=footer(up), context_matches=footer(up)==footer(result),
    pristine_revision=rev, changed_hw=[k for k,v in inputs.items() if v["source"]!=v["compiled_source"]],
    objects={str(p.relative_to(build)):sha(p) for p in sorted(build.rglob("*.vo"))}))
print("checked",len(checked),"libraries; pristine context matches:",footer(up)==footer(result),flush=True)
