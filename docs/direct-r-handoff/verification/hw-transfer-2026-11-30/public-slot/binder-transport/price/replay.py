"""Run on the Linux worker against the load paths of the accepted binder audit."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile

here = Path(__file__).resolve().parent
with tarfile.open(here / "linux-evidence.tar.gz") as archive:
    prior = json.load(archive.extractfile("evidence/logs/BinderTransport.Checked.json"))
    context = archive.extractfile("evidence/context.txt").read().decode().strip()
flags = prior["command"][3:-1] + ["-Q", str(here), "Price"]
records = []
for name, cmd in [
    ("version", ["rocq", "--version"]),
    ("compile", ["rocq", "compile", "-q", *flags, "BinderTransportPrice.v"]),
    ("kernel", ["rocq", "check", "-bytecode-compiler", "yes", "-o", *flags, "Price.BinderTransportPrice"])]:
    now = lambda: datetime.now(timezone.utc).isoformat()
    start = now()
    log = here / (name + ".log")
    with log.open("w") as f:
        proc = subprocess.run(cmd, cwd=here, stdout=f, stderr=subprocess.STDOUT)
    records.append(dict(stage=name, command=cmd, start=start, end=now(), exit=proc.returncode))
    (here / "stages.json").write_text(json.dumps(records, indent=2) + "\n")
    if proc.returncode:
        raise SystemExit(log.read_text()[-2100:])
raw=(here/"kernel.log").read_text()
assert "Modules were successfully checked" in raw and "checking cst:Price.BinderTransportPrice.closed_ceiling" in raw
assert (here/"compile.log").read_text().count("Closed under the global context")==1
footer=lambda s: " ".join(s.split("CONTEXT SUMMARY")[-1].strip("=\n ").split())
match=footer(raw)==footer(context)
(here/"result.json").write_text(json.dumps(dict(kernel_libraries=len(set(re.findall(r"^Checking library: (\S+)$",raw,re.M))),
    kernel_context=raw.split("CONTEXT SUMMARY")[-1].strip(), prior_context_matches=match,
    source_sha256=hashlib.sha256((here/"BinderTransportPrice.v").read_bytes()).hexdigest()),indent=2)+"\n")
with tarfile.open(here/"price-logs.tar.gz","w:gz") as t:
    for n in ["stages.json","version.log","compile.log","kernel.log","result.json"]:t.add(here/n,arcname=n)
print((here/"result.json").read_text(),flush=True)
