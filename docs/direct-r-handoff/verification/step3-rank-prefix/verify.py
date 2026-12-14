"""Check finite search domains, the original Hw sentences, and bounded quantifier agreement."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

repo = Path.cwd()
here = Path(__file__).resolve().parent
transfer = repo / "theories/self_consistency/hw_transfer"
scratch = repo / "_build/rank-prefix-dec3"
scratch.mkdir(exist_ok=True)
work = Path(tempfile.mkdtemp(prefix="audit-", dir=scratch))
print(work, flush=True)

spec = importlib.util.spec_from_file_location("baseline", here.parent /
    "step2-parallel-continuation/compact-typing/audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
baseline = work / "upstream"
baseline.mkdir()
audit.pristine(repo, baseline)

# The optional client and its second Hw load-path entry use the restored
# bundle. Resolve the saved paths relative to this checkout.
loadpath = json.loads((here.parent / "step3-generalization/loadpath.json").read_text())
rocq = Path(os.environ.get("DIRECT_R_LOCAL_HOME", Path.home()/".local/share/pts-rk-ci")) / "opam" / os.environ.get("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci") / "bin/rocq"
os.environ["OCAMLPATH"] = str(rocq.parents[1] / "lib")
flags = []
for directory, namespace in loadpath:
    path = repo / directory
    if not path.is_dir():
        raise FileNotFoundError(path)
    flags.extend(["-Q", str(path), namespace])
units = {
    "ClosedCut": "Laws Stabilizer Carrier Pair Stopped Assignments Endpoint Finite",
    "ClosedGen": "Physical Lookup Meaning Update",
    "GenRule": "Environment Binder Rule",
    "RankWitness": "Cone StandardBits StandardMember",
    "RankCut": "Arithmetic Kernel Geometry Hierarchy Standard Names Objects Endpoint",
    "RankExt": "Powers Bits Ranks Endpoint Prefix Trace Bridge Coverage Gate Restriction Inherit Bank Law Difference Sentences",
    "RankSep": "Logic Interval Dyadic Edges Rules Mask Domain Singleton Filter Candidate Exact Preserve Original Sentences",
    "RankMeet": "Source Rows Least Finite Endpoint Pattern Support Readback Diagnostic Sentence Induction Stress",
    "RankMinimum": "Boundary Tables Segments Semantics Restriction Recovery InitialMeet Sound Sentence",
    "RankPrefix": "Cells Restrict Reader Division SearchBank Bank Trim Policy Patterns Collect Family Publication Sentences Contact Quantified Bounded Escape TopGeometry Chain Unbounded",
    "MinimumControls": "Control",
    "PriorControls": "Control",
    "Controls": "Control",
}
for namespace in units:
    dest = work / namespace
    dest.mkdir()
    flags.extend(["-Q", str(dest), namespace])
roots = []
sources = {}
reports = 0
for namespace, names in units.items():
    for name in names.split():
        unit = namespace+"."+name
        if namespace == "Controls":
            source = here / (name+".v")
        elif namespace == "MinimumControls":
            source = here.parent / "step3-rank-minimum/Control.v"
        elif namespace == "PriorControls":
            source = here.parent / "step3-rank-intersection/Control.v"
        else:
            source = transfer / namespace / (name+".v")
        dest = work / namespace / source.name
        shutil.copyfile(source, dest)
        log = audit.run(work, unit, [rocq,"compile","-q",*flags,dest], repo)
        expected = source.read_text().count("Print Assumptions")
        assert log.read_text().count("Closed under the global context") == expected, log
        sources[unit] = dict(source=str(source.relative_to(repo)), sha256=audit.digest(dest),
                             object=audit.digest(dest.with_suffix(".vo")), reports=expected)
        roots.append(unit)
        reports += expected
# Check every dependency directly, including the two baseline libraries which
# determine the ambient assumption context. No earlier receipt is trusted.
kernel = audit.run(work, "kernel", [rocq,"check","-bytecode-compiler","yes","-o",*flags,
    *roots,"Stdlib.Arith.PeanoNat","Corelib.ssr.ssrunder"], repo)
checked, objects, context = audit.parse_kernel(kernel)
assert len(checked)==len(objects) and set(roots)<=checked
assert context==(baseline/"pristine-context.txt").read_bytes()
audit.write(work/"objects.json", {str(p):audit.digest(p) for p in sorted(objects)})
audit.write(work/"sources.json", sources)
files = [*sorted(work.glob("*.log")), *sorted(work.glob("*.json")),
         *sorted(baseline.glob("*.log")), *sorted(baseline.glob("*.json")),
         baseline/"pristine-context.txt", *sorted(work.glob("*/*.v"))]
archive = work/"evidence.tar.gz"
with tarfile.open(archive, "w:gz") as t:
    for p in files:
        t.add(p, arcname=str(p.relative_to(work)))
with tarfile.open(archive) as t:
    assert set(t.getnames()) == {str(p.relative_to(work)) for p in files}
    for p in files:
        assert hashlib.sha256(t.extractfile(str(p.relative_to(work))).read()).hexdigest()==audit.digest(p)
receipt = dict(units=len(roots), closed_reports=reports, directly_checked=len(checked),
    pristine=json.loads((baseline/"pristine.json").read_text())["libraries"],
    pristine_context=audit.digest(baseline/"pristine-context.txt"), kernel=audit.digest(kernel),
    archive_sha256=audit.digest(archive), members_read_back=len(files),
    source_sha256={k:v["sha256"] for k,v in sources.items()})
audit.write(work/"receipt.json",receipt)
print({k:v for k,v in receipt.items() if k!="source_sha256"},flush=True)
