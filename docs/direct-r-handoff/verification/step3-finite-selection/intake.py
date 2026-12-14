"""Verify the frozen optional dependency cache and the restored original Hw inputs."""

import argparse
import hashlib
import json
from pathlib import Path
import tarfile
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
HW = REPO / "theories/self_consistency/hw_transfer"
HIERARCHY = "21487516e386a79d727241266414f43823b8e8ed778c8d7e39916bf3c618bf34"
WITNESS = "028e219cf17ddff4e00f4cb7e5daf5a8cefcce1e98ad639d500a63cd1aa5ffe4"
HW_ZIP = "3962fead6c47193d6292131027a06364cb5873e4b3d9f79d43a097cc19891ef0"


def sha(path):
    with path.open("rb") as src:
        h = hashlib.sha256()
        for block in iter(lambda: src.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def verify(path, expected):
    if sha(path) != expected:
        raise ValueError(f"Digest mismatch: {path}")


def predecessor(name, expected, inventory):
    parent = HERE.parent / name
    verify(parent / "receipt.json", expected)
    receipt = json.loads((parent / "receipt.json").read_bytes())
    archives = receipt.get("archives", receipt)
    for key in ("sources", "evidence"):
        verify(parent / (key + ".tar.gz"), archives[key]["sha256"])
    with tarfile.open(parent / "evidence.tar.gz") as tar:
        rows = json.load(tar.extractfile(inventory))
    for file, digest in rows.items():
        verify(Path(file), digest)
    return rows


def preflight(pristine):
    hi = predecessor("step3-hierarchy-test", HIERARCHY, "final/closure-sha256.json")
    wi = predecessor("step3-witness-and-hull", WITNESS, "arithmetic/objects.json")
    joined = REPO / "_build/hw-nov30/hw.zip"
    verify(joined, HW_ZIP)
    restored = REPO / "_build/hw-nov30/work/roots/repository/rocq"
    expected = json.loads((HW / "hw-inputs.json").read_bytes())
    for name in set(hi) | set(wi):
        obj = Path(name)
        if obj.parent.name == "Hw":
            rel = obj.with_suffix(".v").name
            verify(obj.with_suffix(".v"), sha(restored / rel))
            expected[rel] = sha(restored / rel)
    with zipfile.ZipFile(joined) as z:
        prefix = "roots/repository/rocq/"
        wanted = {prefix + k for k in expected}
        hits = {}
        with z.open("index/files.jsonl") as stream:
            for line in stream:
                row = json.loads(line)
                if row["path"] in wanted:
                    hits[row["path"][len(prefix):]] = row["sha256"]
    if hits != expected:
        raise ValueError("Original Hw file index differs from referenced pins")
    for rel, digest in expected.items():
        verify(restored / rel, digest)
    data = json.loads((pristine / "pristine.json").read_bytes())
    if data["libraries"] != 150 or data["revision"] != "723cf2ec61c737ae82ba33d2e7db44f650122b0e":
        raise ValueError("Pristine baseline differs")
    for k in ("step3-hierarchy-run/verified/context.txt", "step3-witness-dec3/verify2/context.txt"):
        verify(REPO / "_build" / k, data["context_sha256"])
    verify(pristine / "pristine-context.txt", data["context_sha256"])
    return dict(hierarchy_sha256=HIERARCHY, hierarchy_objects=len(hi),
                witness_sha256=WITNESS, witness_objects=len(wi),
                shared_paths=len(set(hi) & set(wi)), original_hw_zip_sha256=HW_ZIP,
                original_hw_sources=expected, pristine_revision=data["revision"],
                pristine_libraries=data["libraries"], context_sha256=data["context_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pristine", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(preflight(args.pristine), indent=2, sort_keys=True) + "\n")
