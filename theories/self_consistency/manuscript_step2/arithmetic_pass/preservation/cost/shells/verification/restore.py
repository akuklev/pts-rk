"""Restore and verify the exact constructor-replay inputs in an empty directory."""
import hashlib
import json
from pathlib import Path
import sys
import tarfile

here = Path(__file__).resolve().parent
target = Path(sys.argv[1]).resolve()
target.mkdir(exist_ok=False, parents=True)
with tarfile.open(here / "input-delta.tar.gz") as delta, tarfile.open(here.parents[1] / "verification" / "inputs.tar.gz") as base:
    added = set(delta.getnames())
    for name in ["manifest.json", "registered.py", "worker.py"]:
        (target / name).write_bytes(delta.extractfile(name).read())
    sources = json.loads((target / "manifest.json").read_text())["sources"]
    for name, digest in sources.items():
        member = "src/" + name
        data = (delta if member in added else base).extractfile(member).read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(name)
        path = target / member
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
print(f"Restored {len(sources)} checked source hashes to {target}")
