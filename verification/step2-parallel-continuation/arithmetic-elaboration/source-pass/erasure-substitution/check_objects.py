"""Check frozen normal Dune artifacts against fresh Rocq checks and exact prior objects.

Run from the repository root. Arguments are the source-only replay directory,
a frozen normal Dune default directory, a new evidence directory and the
source-pass verification directory containing the two pinned prior receipts.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import runpy
import sys
import tarfile

src, snap, out, receipts = (Path(p).resolve() for p in sys.argv[1:])
out.mkdir()
helper = runpy.run_path(str(src / "checker.py"))
digest = helper["digest"]
save = helper["write_json"]
home = Path(os.environ.get("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
env = dict(os.environ, PATH=str(home / "bin") + ":" + os.environ["PATH"],
           OPAMROOT=str(home / "opam"), OPAMSWITCH=os.environ.get("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci"))
run = helper["Checks"](out, env).run
meta = json.loads((src / "inventory.json").read_bytes())
prior = {}
archives = {
    "product-fields.tar.gz": "ae4a29923eca00432dabcafb5ae66dadf14ab0468b1a610ff69ddff1525668d3",
    "registered-product-fields.tar.gz": "fbd2b7c79b8f18446a9c042bd1bd1604ca4ffffa5f97c2f2d08612f361c80fcc",
}
for archive, expected in archives.items():
    path = receipts / archive
    assert digest(path) == expected
    with tarfile.open(path) as opened:
        result = json.load(opened.extractfile("check/result.json"))
        assert result.get("uncovered", 0) == 0 and result["pristine"] == meta["pristine"]
        for h in json.load(opened.extractfile("check/objects.json")).values():
            prior[h] = archive
pin = receipts / "product-build-pin.tar.gz"
assert digest(pin) == "1bf78150e3f95f203a047935a0a54c5df5142d91348eb850edb737ab469cf9f7"
with tarfile.open(pin) as archive:
    pristine = archive.extractfile("source/pristine-footer.txt").read()
sources = json.loads((src / "original-paths.json").read_bytes())
maps = {}
project = {}
for port, original in sources.items():
    source = snap / original
    ns = Path(port).parent.name
    assert digest(source) == meta["sources"][port] == digest(src / port)
    binary = source.with_suffix(".vo")
    project[binary.resolve()] = (ns + "." + source.stem, digest(binary))
    maps[ns] = source.parent
assert set(meta["project_modules"]) == {n for n, _ in project.values()}
flags = [arg for ns, p in sorted(maps.items(), key=lambda item: len(item[1].parts)) for arg in ("-Q", p, ns)]
commands = ["opam", "exec", "--", "rocq"]
roots = sorted(set(meta["roots"]) | {n for n, h in project.values() if h not in prior})
save(out / "requested.json", roots)


def check_reports():
    report = run("reports", [*commands, "repl", "-q", "-batch", *flags, "-l", src / "reports.v"], out)
    raw = report.read_text()
    for name in meta["reports"]:
        assert re.search("BEGIN " + re.escape(name) + r"\s+Closed under the global context\s+END " + re.escape(name), raw), name


def kernel(label, names):
    argv = [*commands, "check", "-o", "-bytecode-compiler", "yes", *flags, "Stdlib.Arith.PeanoNat", "Corelib.ssr.ssrunder"]
    data = run(label, argv + [s for n in names for s in ("-norec", n)], out).read_bytes()
    assert b"Modules were successfully checked" in data
    assert data[data.index(b"CONTEXT SUMMARY"):] == pristine
    checked = {s.decode() for s in re.findall(rb"^Checking library: (\S+)\s*$", data, re.M)}
    assert set(names) <= checked
    paths = {Path(os.fsdecode(s)).resolve() for s in re.findall(rb"^\[intern (.+?\.vo) \.\.\.", data, re.M)}
    return checked, paths


def logical(p):
    if p in project:
        return project[p][0]
    for name in ("Corelib", "Stdlib"):
        if name in p.parts:
            return ".".join(p.with_suffix("").parts[p.parts.index(name):])
    for marker, prefix in (("/lib/coq/theories/", "Corelib."), ("/lib/coq/user-contrib/", "")):
        if marker in str(p):
            return prefix + ".".join(Path(str(p).split(marker, 1)[1]).with_suffix("").parts)
    raise ValueError(p)


versions = run("versions", ["opam", "list", "--installed", "--short", "--columns=name,version", *helper["PINNED"]], out)
assert dict(l.split() for l in versions.read_text().splitlines() if l.strip() and l.split()[0] in helper["PINNED"]) == helper["PINNED"]
with ThreadPoolExecutor(max_workers=2) as workers:
    reports = workers.submit(check_reports)
    proof = workers.submit(kernel, "kernel", roots)
    checked, paths = proof.result()
    reports.result()
assert set(project) <= paths
objects = {p: digest(p) for p in paths}
remaining = [logical(p) for p, h in objects.items() if h not in prior and logical(p) not in checked]
if remaining:
    extra, loaded = kernel("kernel-supplement", sorted(set(remaining) | set(meta["roots"])))
    assert loaded <= paths
    checked |= extra
coverage = {}
for p, h in sorted(objects.items()):
    name = logical(p)
    assert name not in coverage
    coverage[name] = {"sha256": h, "proof": "direct" if name in checked else prior[h]}
assert set(checked) <= set(coverage)
save(out / "coverage.json", coverage)
save(out / "result.json", dict(platform=platform.platform(), versions=helper["PINNED"], roots=meta["roots"], reports=meta["reports"],
     source_inventory=digest(src / "inventory.json"), project_modules=len(project), loaded=len(paths),
     directly_checked=len(checked), matched_prior_only=len(paths)-len(checked), uncovered=0, prior_receipts=archives,
     pristine=meta["pristine"], context_matches=True, context_sha256=hashlib.sha256(pristine).hexdigest()))
print(f"{len(paths)} loaded, {len(checked)} checked directly, {len(meta['reports'])} closed", flush=True)
