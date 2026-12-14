"""Bind the manuscript's listings and badges to the audited Rocq revisions."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys
import tarfile
import zipfile

paper = Path(__file__).resolve().parent
repo = paper.parent.parent
work = Path(sys.argv[1])
article = paper / "hilbert-roundtrip.LaTeX.md"
evidence = repo / "docs/direct-r-handoff/verification/mm0-compiler/hilbert-roundtrip"
badges = runpy.run_path(str(repo / "internal-consistency/check-listings.py"))
wire = json.loads((evidence / "wire/receipt.json").read_text())
total = json.loads((evidence / "total/receipt.json").read_text())
nat_wire = json.loads((evidence / "power-of-two-nats.json").read_text())
hashes = {**total["sources"], **wire["manifest"], **nat_wire["sources"]}
sources = {Path(name).stem: repo / name for name in hashes
           if name.startswith("theories/mm0_compiler/") and name.endswith(".v")}
text = article.read_text()
blocks = re.findall(r"^```coq\n(.*?)\n```$", text, re.M | re.S)
listing_sources = []
for block in blocks:
    matches = [p for p in sources.values() if block + "\n" in p.read_text()]
    if len(matches) != 1:
        raise ValueError(f"Expected one audited source for {block.splitlines()[0]}")
    listing_sources.append(matches[0])
modules = re.findall(r"Rocq(?:Proof|Def)\{(\w+)\.", text)
entries, marks, expected = badges["collect"](
    article, listing_sources, [sources[m] for m in set(modules)], True)
files = {p: p.read_bytes() for p in sorted({e.path for e in entries.values()})}
for path, data in files.items():
    if hashlib.sha256(data).hexdigest() != hashes[str(path.relative_to(repo))]:
        raise ValueError(f"Source differs from kernel-checked revision: {path}")
badges["write_sources"](work, entries, marks, expected, files, False)

# Include the actual worked example so the reader can replay both verifiers.
archive = evidence / "wire/evidence.tar.gz"
if hashlib.sha256(archive.read_bytes()).hexdigest() != wire["archive_sha256"]:
    raise ValueError("Wire evidence archive differs from receipt")
with tarfile.open(archive, "r:gz") as src, zipfile.ZipFile(work / "Rocq-sources.zip", "a") as out:
    for name in ("expected.bin", "theorem.mm0", "theorem.mmb"):
        key = "cases/from-redex/" + name
        data = src.extractfile(key).read()
        if hashlib.sha256(data).hexdigest() != wire["manifest"][key]:
            raise ValueError(key)
        if name == "expected.bin":
            migrate = runpy.run_path(str(repo / "normsubst-typechecker/etc/migrate-base255.py"))["migrate"]
            data = bytes(migrate(data))
            if hashlib.sha256(data).hexdigest() != nat_wire[name]:
                raise ValueError("Migrated example differs from the checked round trip")
        out.writestr(zipfile.ZipInfo("example/" + name), data, compress_type=zipfile.ZIP_DEFLATED)
print(f"{len(blocks)} exact Rocq extracts, {len(files)} verified source files and three example files.")
