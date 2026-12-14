"""Reconstitute the complete supplemental input from the exact two frozen archives."""
import hashlib
import json
from pathlib import Path
import shutil
import sys

base, delta, dest = (Path(p).resolve() for p in sys.argv[1:])
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(base/"manifest.json") == "e6596cad5a8364926bef544f4dd88e57fff8284d6d65398be9a4aa18605d689c"
manifest = json.loads((delta/"manifest.json").read_text())
dest.mkdir(parents=True,exist_ok=False)
for name, digest in manifest["sources"].items():
    source = delta/"src"/name
    if not source.exists():
        source = base/"src"/name
    assert sha(source) == digest, name
    target = dest/"src"/name
    target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source,target)
for name in ["manifest.json","worker.py","registered.py"]:
    shutil.copyfile(delta/name,dest/name)
print("restored",len(manifest["sources"]),"verified project inputs")

