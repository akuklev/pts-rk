"""Select exact source-matching registered dependencies for an independent local replay."""
import hashlib
import json
from pathlib import Path
import re
import sys

repo = Path(sys.argv[1]).resolve()
build = Path(sys.argv[2]).resolve()
manifest = json.loads(Path("manifest.json").read_text())
libraries = {}
for dune in (repo/"theories").rglob("dune"):
    m = re.search(r"\(rocq\.theory\s+\(name ([\w.]+)\)",dune.read_text())
    if m:
        libraries[m[1]] = build/dune.parent.relative_to(repo)
objects = {}
for name, expected in manifest["sources"].items():
    lib, unit = name.split("/")
    if lib in {"PropagationAudit","ManuscriptRoundPropagation","ManuscriptOpenRounds","ManuscriptIdentityRound","ManuscriptRoundTerminal","ManuscriptStableRound"}:
        continue
    source = libraries[lib]/unit
    obj = source.with_suffix(".vo")
    if obj.exists() and source.exists() and hashlib.sha256(source.read_bytes()).hexdigest() == expected:
        # Pin bytes once. The worker verifies the destination again before replay.
        objects[name] = [str(obj),hashlib.sha256(obj.read_bytes()).hexdigest()]
Path("registered.json").write_text(json.dumps(objects,indent=2,sort_keys=True)+"\n")
print("matched registered inputs",len(objects))

