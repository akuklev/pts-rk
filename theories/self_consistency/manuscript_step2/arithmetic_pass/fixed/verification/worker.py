"""Check a staged, SHA-256-addressed source closure on the pinned Linux worker."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import platform
import re
import subprocess

here = Path.cwd()
src, build = here/"src", here/"build"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def save(n, obj):
    (here/n).write_text(json.dumps(obj, indent=2)+"\n")
def run(name, args):
    log = here/(name+".log")
    now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
    start = now()
    with log.open("wb") as out:
        rc = subprocess.run(args, cwd=src, stdout=out, stderr=subprocess.STDOUT).returncode
    save(name+".json", dict(argv=list(map(str, args)), start=start, end=now(), exit=rc, log_sha256=sha(log)))
    print(name, rc, flush=True)
    if rc:
        raise RuntimeError(log.read_text()[-3000:])
    return log.read_text()
manifest = json.loads((here/"staged.json").read_text())
assert manifest == {str(p.relative_to(src)):sha(p) for p in src.rglob("*") if p.is_file()}
version = run("version", ["rocq", "--version"])
run("packages", ["opam", "list", "--installed", "--columns=name,version", "--short", "--color=never"])
compiled = run("compile", ["dune", "build", "--root", src, "--build-dir", build, "--cache=disabled", "--display=short",
                            "--no-buffer", "-j", "4", "FixedPassAudit/Probe.vo", "PTSrk/Ranks.vo"])
reports = re.findall(r"BEGIN ([\w.]+)\nClosed under the global context\nEND \1", compiled)
expected = re.findall(r"^Print Assumptions ([\w.]+)\.", (src/"FixedPassAudit/Probe.v").read_text(), re.M)
assert reports == expected and len(reports)==11
args = [part for d in sorted(src.iterdir()) if d.is_dir() for part in ("-Q", build/"default"/d.name, d.name)]
ctx, counts = [], {}
for label, endpoint in [("pristine","PTSrk.Ranks"), ("candidate","FixedPassAudit.Probe")]:
    raw = run(label, ["rocq", "check", "-o", "-bytecode-compiler", "yes", *args, endpoint])
    checked = set(re.findall(r"^Checking library: (\S+)\s*$", raw, re.M))
    assert endpoint in checked and "Modules were successfully checked" in raw
    if label == "candidate":
        assert set(json.loads((here/"roots.json").read_text())["candidate"]) <= checked
    counts[label] = len(checked)
    ctx.append(raw[raw.index("CONTEXT SUMMARY"):])
assert ctx[0]==ctx[1]
(here/"context.txt").write_text(ctx[0])
save("objects.json",{p:sha(build/"default"/Path(p).with_suffix(".vo")) for p in manifest if p.endswith(".v")})
save("receipt.json", dict(objects_sha256=sha(here/"objects.json"),roots_sha256=sha(here/"roots.json"),host=platform.node(), platform=platform.platform(), version=version.strip(), checked=counts,
    identical_context=True, closed=reports, staged_sha256=sha(here/"staged.json"),
    source_inputs=sum(k.endswith(".v") for k in manifest), worker=str(here)))
