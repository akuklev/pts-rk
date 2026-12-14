"""Verify the frozen sources, two-host pristine evidence and the candidate receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work",type=Path)
args = parser.parse_args()
package = Path(__file__).resolve().parent
repo = next(p for p in package.parents if (p/".git").exists())
work = args.work.resolve()
evidence = work/"evidence"
result = json.loads((evidence/"result.json").read_bytes())
info = json.loads((package/"inventory.json").read_bytes())

def sha(data):
    return hashlib.sha256(data).hexdigest()

with tarfile.open(package/"source.tar.gz") as tar:
    assert {m.name for m in tar if m.isfile()} == set(info["sources"]) | {"inventory.json"}
    for path, digest in info["sources"].items():
        assert sha(tar.extractfile(path).read()) == digest == sha((work/path).read_bytes())
    assert sha(tar.extractfile("inventory.json").read()) == result["inventory_sha256"]
for path, original in info["original_paths"].items():
    if path.startswith("candidate/"):
        assert sha((repo/original).read_bytes()) == info["sources"][path], original

with tarfile.open(package/"linux-pristine-evidence.tar.gz") as tar:
    pristine = json.load(tar.extractfile("evidence/pristine.json"))
    for name,digest in pristine["logs"].items():
        assert sha(tar.extractfile("evidence/"+name).read()) == digest
    assert pristine["source_sha256"] == {p:h for p,h in info["sources"].items() if p.startswith("upstream/")}
    assert pristine["pristine"] == result["pristine"]
    assert pristine["coverage"] == result["coverage"]["upstream"]
    assert tar.extractfile("evidence/upstream-context.txt").read() == (evidence/"context.txt").read_bytes()
for phase in ("upstream", "candidate"):
    built = work/(phase+"-build")/"default"
    loaded = json.loads((evidence/(phase+"-objects.json")).read_bytes())
    for module in info[phase]:
        lib, unit = module.rsplit(".", 1)
        obj = built/lib/(unit+".vo")
        assert loaded[str(obj)] == sha(obj.read_bytes()), obj
assert result["context_matches"]
assert set(result["assumption_reports"]) == set(info["reports"])
assert all(b == "Closed under the global context" for b in result["assumption_reports"].values())
for stage in ("versions","candidate-build","candidate-kernel","upstream-build","upstream-kernel","reports"):
    status = json.loads((evidence/(stage+".json")).read_bytes())
    assert status["exit"] == 0 and sha((evidence/(stage+".log")).read_bytes()) == status["log_sha256"]
    if stage.endswith("-build"):
        assert "-j" in status["argv"] and status["argv"][status["argv"].index("-j")+1] == "1"
        assert "--cache=disabled" in status["argv"]
assert sha((evidence/"context.txt").read_bytes()) == result["context_sha256"]
archive = package/"candidate-evidence.tar.gz"
with tarfile.open(archive,"w:gz") as t:
    for f in sorted(evidence.iterdir()):
        t.add(f,arcname=f.name)
with tarfile.open(archive) as t:
    for f in sorted(evidence.iterdir()):
        assert sha(t.extractfile(f.name).read()) == sha(f.read_bytes())
record = dict(result,linux_pristine=pristine["coverage"],linux_candidate="not run: transfer rejected by automatic approval review",
              linux_worker="/home/akuklev/pts-rk-priced-substitution.GqIu5BjL",
              roots=info["roots"], named_reports=len(info["reports"]), archive_sha256={
                  n:sha((package/n).read_bytes()) for n in ("source.tar.gz","linux-pristine-evidence.tar.gz",archive.name)})
(package/"receipt.json").write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
print(result["host"],result["coverage"],len(info["reports"]),result["context_sha256"])
