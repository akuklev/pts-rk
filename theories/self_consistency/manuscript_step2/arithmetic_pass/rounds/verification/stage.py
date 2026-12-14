"""Freeze the exact Rocq proof closure and the pristine kernel source hashes."""
from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import sys

package = Path(__file__).resolve().parent
root = next(p for p in package.parents if (p / ".git").exists())
work = Path(sys.argv[1]).resolve()
work.mkdir(parents=True, exist_ok=False)
src = work / "src"
src.mkdir()
base = root / "theories"
step = base / "self_consistency/manuscript_step2"
paths = {"PTSrk":base,"PTSrk.NormalizationComplexity":base/"NormalizationComplexity",
         "Interpretation_of_R":base/"Interpretation_of_R","PTSrk.SelfConsistency":base/"self_consistency","PTSrk.FiniteObservations":step/"constant_separation",
         "ManuscriptArithmeticDecoration":step/"arithmetic_decoration","ManuscriptObservationCost":step/"observation_cost",
         "ManuscriptArithmeticPass":step/"arithmetic_pass","ManuscriptPassSize":step/"arithmetic_pass/size",
         "ManuscriptFixedPass":step/"arithmetic_pass/fixed","ManuscriptPassRounds":step/"arithmetic_pass/rounds","RoundRunAudit":package}
sha=lambda b:hashlib.sha256(b).hexdigest()
def save(name, data):
    (work/name).write_text(json.dumps(data,sort_keys=True,indent=2)+"\n")
def closure(initial):
    stack=[initial]
    found=set()
    while stack:
        lib, unit=stack.pop()
        if (lib,unit) in found:
            continue
        found.add((lib,unit))
        data=(paths[lib]/(unit+".v")).read_text()
        for dep, names in re.findall(r"^From ([\w.]+) Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.",data,re.M):
            if dep in paths:
                stack.extend((dep,m) for m in names.replace("-(notations)","").split())
            elif dep.split(".")[0] not in {"Stdlib","Coq","Corelib","Equations"}:
                raise ValueError((lib,unit,dep))
        for names in re.findall(r"^Require\s+(?:(?:Import|Export)\s+)?([\w\s.]+?)\.(?=\s|$)",data,re.M):
            for mod in names.split():
                d,_,m=mod.rpartition(".")
                d=d or lib
                if d in paths and (paths[d]/(m+".v")).is_file():
                    stack.append((d,m))
    return found
candidate=closure(("RoundRunAudit","Probe"))
baseline=closure(("PTSrk","Ranks"))
pristine="723cf2ec61c737ae82ba33d2e7db44f650122b0e"
earlier=[]
(src/"dune-project").write_text("(lang dune 3.23)\n(using rocq 0.13)\n")
for lib in paths:
    (src/lib).mkdir()
    (src/lib/"dune").write_text(f"(rocq.theory (name {lib}) (theories Stdlib Equations {' '.join(earlier)}))\n")
    earlier.append(lib)
for lib, unit in sorted(candidate|baseline):
    dest=src/lib/(unit+".v")
    shutil.copyfile(paths[lib]/dest.name,dest)
    if lib=="PTSrk":
        original=subprocess.check_output(["git","show",pristine+":theories/"+dest.name],cwd=root)
        assert original==dest.read_bytes(),dest
probe=src/"RoundRunAudit/Probe.v"
probe.write_text(re.sub(r"^Print Assumptions ([\w.]+)\.",lambda m:
    f'Goal True. idtac "BEGIN {m[1]}". Abort.\n{m[0]}\nGoal True. idtac "END {m[1]}". Abort.',probe.read_text(),flags=re.M))
save("staged.json",{str(p.relative_to(src)):sha(p.read_bytes()) for p in src.rglob("*") if p.is_file()})
save("roots.json",dict(candidate=sorted(l+"."+u for l,u in candidate),pristine=pristine,
                       revision=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()))
shutil.copyfile(package/"worker.py",work/"worker.py")
print(len(candidate),len(baseline),"candidate and pristine source units")
