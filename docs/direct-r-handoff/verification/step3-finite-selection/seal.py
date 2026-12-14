"""Seal a completed private run and read back its exact source and evidence archives."""
import argparse
from datetime import datetime, timezone
import hashlib
import io
import json
from pathlib import Path
import tarfile

from intake import HERE, REPO, sha, verify

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("candidate", type=Path)
parser.add_argument("pristine", type=Path)
parser.add_argument("output", type=Path, help="directory for receipt and archives")
args = parser.parse_args()
work = args.candidate.resolve()
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=True)
for name in ("sources.tar.gz", "evidence.tar.gz", "receipt.json"):
    if (out / name).exists():
        raise FileExistsError(out / name)


def pack(filename, files):
    path = out / filename
    hashes = {k: sha(p) for k, p in files.items()}
    manifest = json.dumps(hashes, sort_keys=True, indent=2).encode() + b"\n"
    with tarfile.open(path, "x:gz") as t:
        for name, file in sorted(files.items()):
            t.add(file, arcname=name, recursive=False)
        row = tarfile.TarInfo("manifest.json")
        row.size = len(manifest)
        t.addfile(row, io.BytesIO(manifest))
    with tarfile.open(path, "r:gz") as t:
        if sorted(t.getnames()) != sorted([*files, "manifest.json"]):
            raise ValueError(f"{filename}: archive members differ")
        if t.extractfile("manifest.json").read() != manifest:
            raise ValueError(f"{filename}: manifest differs")
        for name, digest in hashes.items():
            if hashlib.sha256(t.extractfile(name).read()).hexdigest() != digest:
                raise ValueError(f"{filename}: {name} differs")
    return dict(name=filename, sha256=sha(path), members=len(files) + 1, all_members_read_back=True)


def read(path):
    return json.loads(path.read_bytes())


result = read(work / "result.json")
stages = read(work / "stages.json")
freeze = read(work / "freeze.json")
for s in stages:
    if s["exit"]:
        raise ValueError(s["stage"])
    verify(work / (s["stage"] + ".log"), s["log_sha256"])
for key in ("stages", "kernel", "closure", "coverage", "context"):
    ext = {"kernel":"log","context":"txt"}.get(key,"json")
    verify(work / f"{key}.{ext}", result[key + "_sha256"])
verify(args.pristine / "pristine-context.txt", result["context_sha256"])
for path, digest in read(work / "closure.json").items():
    verify(Path(path), digest)
sources = {}
for key, digest in result["fresh_sources"].items():
    lib, unit = key.split(".")
    local = work / lib / (unit + ".v")
    original = HERE / local.name if lib == "SelectionAudit" else REPO / "theories/self_consistency/hw_transfer" / lib / local.name
    verify(original, digest)
    verify(local, digest)
    verify(local.with_suffix(".vo"), result["fresh_objects"][key])
    sources[str(original.relative_to(REPO))] = local
for rel, digest in freeze.get("registrations", {}).items():
    verify(REPO / rel, digest)
    sources[rel] = REPO / rel
for tool in ("intake.py","replay.py","seal.py"):
    sources[str((HERE / tool).relative_to(REPO))] = HERE / tool
evidence = {"candidate/" + p.name:p for p in work.iterdir() if p.is_file() and p.suffix in (".log",".json",".txt")}
evidence.update({"pristine/" + p.name:p for p in args.pristine.iterdir() if p.is_file() and p.suffix in (".log",".json",".txt",".tar")})
receipt = dict(status="accepted", sealed_utc=datetime.now(timezone.utc).isoformat(),
               units=result["modules"], probe_units=result["independent_probes"],
               closed_reports=sum(result["closed"].values()), reports=result["closed"],
               directly_checked=result["direct"], loaded_objects=len(read(work / "closure.json")),
               exact_prior_matches=result["exact_prior_matches"], uncovered=0,
               pristine_libraries=read(args.pristine/"pristine.json")["libraries"],
               kernel_start=stages[-1]["start"], kernel_end=stages[-1]["end"],
               kernel_sha256=result["kernel_sha256"], identical_context_sha256=result["context_sha256"],
               freeze_sha256=sha(work/"freeze.json"), predecessor=read(work/"intake.json"),
               sources=pack("sources.tar.gz",sources), evidence=pack("evidence.tar.gz",evidence))
dest=out/"receipt.json"
dest.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
if read(dest) != receipt:
    raise ValueError("Receipt readback differs")
for group in ("sources","evidence"):
    verify(out / receipt[group]["name"], receipt[group]["sha256"])
print(f"{receipt['units']} units, {receipt['probe_units']} probes, {receipt['closed_reports']} closed; "
      f"{receipt['directly_checked']} checked, pristine {receipt['pristine_libraries']}; receipt {sha(dest)}")
