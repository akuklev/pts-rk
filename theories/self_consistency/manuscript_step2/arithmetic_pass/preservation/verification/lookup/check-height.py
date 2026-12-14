#!/usr/bin/env python3
"""Compile the single-extension bound and recursively check it with pristine Ranks as a comparison root."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("out", type=Path)
args = parser.parse_args()
root = Path.cwd()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
source = Path(__file__).resolve().with_name("LookupHeight.v")
shutil.copyfile(source, out / source.name)
cache = Path(os.environ.get("PTSRK_DEV_BUILD_DIR", root / "_build/rocq-dev-step2-receiving")) / "default/theories"
switch = Path(os.environ.get("PTSRK_SWITCH", Path.home() / ".local/share/pts-rk-ci/opam/pts-rk-ci"))
env = dict(os.environ, PATH=f"{switch}/bin:{os.environ['PATH']}", OCAMLPATH=str(switch / "lib"))
paths = ["-Q", cache, "PTSrk", "-Q", cache / "self_consistency", "PTSrk.SelfConsistency", "-Q", out, "LookupAudit"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


receipt = dict(source_sha256=sha(source), runner_sha256=sha(Path(__file__)), commands=[])


def save():
    (out / "height.json").write_text(json.dumps(receipt, indent=2) + "\n")


def run(stage, argv):
    command = list(map(str, argv))
    path = out / (stage + ".log")
    start = now()
    with path.open("wb") as log:
        result = subprocess.run(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT)
    receipt["commands"].append(dict(stage=stage, argv=command, cwd=str(out), start=start,
                                    end=now(), exit=result.returncode, sha256=sha(path)))
    save()
    if result.returncode:
        raise SystemExit(path.read_text(errors="replace")[-2000:])
    return path.read_text()


compile_log = run("compile", ["rocq", "compile", "-q", *paths, source.name])
assert compile_log.count("Closed under the global context") == 1
kernel_log = run("kernel", ["rocq", "check", "-bytecode-compiler", "yes", "-o", *paths,
                            "LookupAudit.LookupHeight", "PTSrk.Ranks"])
libraries = [line.removeprefix("Checking library: ") for line in kernel_log.splitlines()
             if line.startswith("Checking library: ")]
assert {"LookupAudit.LookupHeight", "PTSrk.Ranks"} <= set(libraries)
assert "Modules were successfully checked" in kernel_log
receipt.update(closed_reports=1, libraries_checked=len(libraries), object_sha256=sha(out / "LookupHeight.vo"),
               context=kernel_log.split("CONTEXT SUMMARY", 1)[1].strip(), ended=now())
save()
print(f"{len(libraries)} libraries, one closed report")
