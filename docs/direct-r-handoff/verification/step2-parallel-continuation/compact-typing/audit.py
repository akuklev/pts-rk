"""Focused local checks on frozen registered Rocq objects, and pristine comparison."""
from pathlib import Path
import argparse
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import subprocess
import tarfile

PRISTINE = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
FOCUS = Path("theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing")
PINS = {"rocq-core":"9.2.0", "ocaml-base-compiler":"4.14.2", "dune":"3.23.1",
        "rocq-equations":"1.3.2+9.2", "rocq-stdlib":"9.1.0"}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def run(work, phase, command, cwd):
    command = list(map(str, command))
    start = dt.datetime.now(dt.timezone.utc)
    log = work/(phase+".log")
    toolhome = Path(os.environ.get("DIRECT_R_LOCAL_HOME", Path.home()/".local/share/pts-rk-ci"))
    env = dict(os.environ, PATH=str(toolhome/"bin")+":"+os.environ["PATH"],
               OPAMROOT=str(toolhome/"opam"), OPAMSWITCH=os.environ.get("DIRECT_R_LOCAL_SWITCH","pts-rk-ci"))
    with log.open("wb") as stream:
        r = subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    end = dt.datetime.now(dt.timezone.utc)
    write(work/(phase+".json"), dict(argv=command, cwd=str(cwd), start=start.isoformat(), end=end.isoformat(),
                                    exit=r.returncode, log_sha256=digest(log)))
    if r.returncode:
        raise RuntimeError(f"{phase} returned {r.returncode}; see {log}")
    return log

def tool(*parts):
    return ["opam", "exec", "--", *parts]

def parse_kernel(log):
    raw = log.read_bytes()
    assert raw.count(b"Modules were successfully checked") == 1
    assert raw.count(b"CONTEXT SUMMARY") == 1
    checked = set(s.decode() for s in re.findall(rb"^Checking library: ([\w.']+)\s*$",raw,re.M))
    paths = {Path(os.fsdecode(s)) for s in re.findall(rb"^\[intern (.+?\.vo) \.\.\.",raw,re.M)}
    assert paths and checked
    return checked, paths, raw[raw.index(b"CONTEXT SUMMARY"):]

def pristine(repo, work):
    versions = run(work,"versions",["opam","list","--installed","--short","--columns=name,version",*PINS],repo)
    assert dict(row.split() for row in versions.read_text().splitlines() if row.split() and row.split()[0] in PINS)==PINS
    src = work/"pristine"; src.mkdir()
    archive = work/"pristine-src.tar"
    run(work,"pristine-archive",["git","archive","--format=tar","-o",archive,PRISTINE,"dune-project","theories"],repo)
    run(work,"pristine-extract",["tar","-xf",archive,"-C",src],repo)
    build = work/"pristine-build"
    run(work,"pristine-build",tool("dune","build","--root",src,"--build-dir",build,"--cache=disabled",
        "--display=short","--no-buffer","-j","1","theories/Ranks.vo"),src)
    log = run(work,"pristine-kernel",tool("rocq","check","-bytecode-compiler","yes","-o","-Q",
              build/"default/theories","PTSrk","PTSrk.Ranks"),src)
    checked, paths, context = parse_kernel(log)
    assert len(checked)==len(paths) and {f"PTSrk.{p.stem}" for p in (src/"theories").glob("*.v")} <= checked
    (work/"pristine-context.txt").write_bytes(context)
    write(work/"pristine.json",dict(revision=PRISTINE, libraries=len(checked), context_sha256=digest(work/"pristine-context.txt"),
        objects={str(p):digest(p) for p in sorted(paths)}, sources={str(p.relative_to(src)):digest(p) for p in sorted(src.rglob("*.v"))}))
    print(f"Pristine kernel checked {len(checked)} libraries.", flush=True)

# These archived manifests report byte-for-byte coverage of the objects.
HIST = Path("verification/step2-parallel-continuation/arithmetic-elaboration/source-pass")
DESC = Path("docs/direct-r-handoff/verification/step2-parallel-continuation/descendant-formation")
PARENTS = {
    HIST/"product-fields.tar.gz": "ae4a29923eca00432dabcafb5ae66dadf14ab0468b1a610ff69ddff1525668d3",
    HIST/"registered-product-fields.tar.gz": "fbd2b7c79b8f18446a9c042bd1bd1604ca4ffffa5f97c2f2d08612f361c80fcc",
    HIST/"erasure-substitution/registered.tar.gz": "80c31b97169c8677e35608505fa91b217207c68d5c289b7b46cdfb75e03bdd14",
    DESC/"sources.tar.gz": "4ad71e134c585881db66e0e60c2f878730324d9b05f45f343f83bf8075e74b0c",
    DESC/"macos-evidence.tar.gz": "47fbb61c0788f8bb38896de363d5bd6f7f50eeee417c6cce7f95327b941fb813",
}

def accepted_parents(repo, context):
    accepted = {}
    for rel, expected in PARENTS.items():
        assert digest(repo/rel)==expected, rel
        if rel.parent==DESC:
            continue
        with tarfile.open(repo/rel) as archive:
            receipt = json.load(archive.extractfile("check/result.json"))
            assert receipt["uncovered"]==0 and receipt["pristine"]==PRISTINE
            assert receipt.get("pristine_context_sha256",receipt.get("context_sha256"))==hashlib.sha256(context).hexdigest()
            if "check/objects.json" in archive.getnames():
                data = archive.extractfile("check/objects.json").read()
                if "objects_sha256" in receipt:
                    assert hashlib.sha256(data).hexdigest()==receipt["objects_sha256"]
                hashes = list(json.loads(data).values())
            else:
                hashes = [item["sha256"] for item in json.load(archive.extractfile("check/coverage.json")).values()]
            assert len(hashes)==receipt["loaded"]
            accepted.update({h:str(rel) for h in hashes})
    with tarfile.open(repo/DESC/"macos-evidence.tar.gz") as archive:
        raw = archive.extractfile("kernel.log").read()
        checked = {s.decode() for s in re.findall(rb"^Checking library: (\S+)\s*$",raw,re.M)}
        assert b"Modules were successfully checked" in raw and raw.endswith(context)
        assert len(checked)==json.load(archive.extractfile("result.json"))["checked"]
    with tarfile.open(repo/DESC/"sources.tar.gz") as archive:
        manifest = json.load(archive.extractfile("manifest.json"))
        assert manifest["pristine"]==PRISTINE and set(manifest["pairs"])<=checked
        accepted.update({item["object"]:str(DESC/"sources.tar.gz") for item in manifest["pairs"].values()})
    return accepted

def namespaces(repo, build):
    result = {}
    for dune in (repo/"theories").rglob("dune"):
        match = re.search(r"\(rocq\.theory\s+\(name\s+([\w.]+)\)", dune.read_text())
        folder = build/dune.parent.relative_to(repo)
        if match and folder.is_dir():
            result[folder] = match[1]
    return result

def flags(maps):
    return [arg for path,ns in sorted(maps.items(),key=lambda x:(len(x[0].parts),str(x[0]))) for arg in ("-Q",path,ns)]

def full_name(path, maps):
    # Return the most local Dune namespace, or a switch library's logical name.
    for folder in path.parents:
        if folder in maps:
            return maps[folder]+"."+".".join(path.relative_to(folder).with_suffix("").parts)
    for marker, ns in [("/lib/coq/theories/","Corelib."),("/lib/coq/user-contrib/","")]:
        if marker in str(path):
            return ns+".".join(Path(str(path).split(marker,1)[1]).with_suffix("").parts)
    raise ValueError(f"No logical mapping for {path}")

def probe_source(work, focus, reports):
    requests = [f"Require {name}." for name in sorted(focus)]
    (work/"Closure.v").write_text("\n".join(requests)+"\n")
    for name in reports:
        requests += [f'Goal True. idtac "BEGIN {name}". Abort.',f"Print Assumptions {name}.",
                     f'Goal True. idtac "END {name}". Abort.']
    (work/"reports.v").write_text("\n".join(requests)+"\n")

def candidate(repo, work, default, extra, source_list, previous, extra_reports):
    context = (work/"pristine-context.txt").read_bytes()
    base = json.loads((work/"pristine.json").read_text())
    assert digest(work/"pristine-context.txt")==base["context_sha256"] and base["revision"]==PRISTINE
    maps = namespaces(repo, default)
    focus = {}
    sources = (repo/FOCUS).rglob("*.v") if source_list is None else (
        repo/line for line in source_list.read_text().splitlines() if line.strip())
    inputs = sorted(set(sources) | {repo/p for p in extra})
    reports = []
    for src in inputs:
        cached = default/src.relative_to(repo)
        assert cached.parent in maps and cached.with_suffix(".vo").is_file(), src
        body = src.read_bytes()
        assert cached.read_bytes()==body, f"Source differs from registered copy: {src}"
        module = maps[cached.parent]+"."+src.stem
        with cached.with_suffix(".glob").open("rb") as glob:
            assert glob.readline().strip()==b"DIGEST "+hashlib.md5(body).hexdigest().encode(), f"Stale glob: {src}"
            assert glob.readline().strip()==b"F"+module.encode()
        focus[module] = src
        for item in re.findall(r"(?m)^\s*Print\s+Assumptions\s+([\w.']+)\s*\.",body.decode()):
            name = module+"."+item
            if name not in reports:
                reports.append(name)
    for selector in ("ManuscriptCompactEntry.Packet.bounded_result","ManuscriptCompactDonor.Processed.from_typing"):
        if selector.rsplit(".",1)[0] in focus and selector not in reports:
            reports.append(selector)
    if (work/"source-freeze.json").is_file():
        source_freeze=json.loads((work/"source-freeze.json").read_text())
        assert source_freeze=={str(p.relative_to(repo)):digest(p) for p in inputs}, "source freeze changed"
    if previous is None:
        assert any(p.parent.name=="entry" and p.stem=="Endpoint" for p in focus.values())
        assert any(".Endpoint." in n and n.startswith(m+".") for m,p in focus.items() if p.parent.name=="entry" for n in reports)
    for n in extra_reports:
        assert n.rsplit(".",1)[0] in focus
        if n not in reports:
            reports.append(n)
    probe_source(work, focus, reports)
    probe_dir = work/"discovery"; probe_dir.mkdir()
    shutil.copyfile(work/"Closure.v",probe_dir/"Closure.v")
    discover = [*flags(maps),"-Q",probe_dir,"CompactAuditDiscovery"]
    run(work,"load-imports",tool("rocq","compile","-q",*discover,"Closure.v"),probe_dir)
    log = run(work,"discover",tool("rocq","check","-norec","CompactAuditDiscovery.Closure","-o",*discover),probe_dir)
    _, original, _ = parse_kernel(log)
    original.remove(probe_dir/"Closure.vo")
    frozen = work/"frozen"; frozen.mkdir()
    physical = {}
    records = {}
    frozen_maps = {}
    for obj in sorted(original):
        name = full_name(obj,maps)
        assert name not in records, name
        sha = digest(obj)
        rec = {"object":sha}
        if obj.is_relative_to(default):
            ns,unit = name.rsplit(".",1)
            folder = frozen/ns; folder.mkdir(exist_ok=True)
            frozen_maps[folder] = ns
            copy = folder/(unit+".vo")
            shutil.copyfile(obj,copy)
            assert digest(copy)==sha
            source = obj.with_suffix(".v")
            frozen_src = folder/(unit+".v")
            shutil.copyfile(source,frozen_src)
            rec.update(source=digest(frozen_src), path=str(source.relative_to(default)))
            if name in focus:
                assert rec["source"]==digest(focus[name])
            physical[copy] = name
        else:
            physical[obj] = name
        records[name] = rec
    assert set(focus)<=records.keys()
    for ns in {m.rsplit(".",1)[0] for m in focus}:
        dune = next(path for path,n in maps.items() if n==ns)
        shutil.copyfile(repo/dune.relative_to(default)/"dune",frozen/ns/"dune")
    write(work/"frozen.json",records)
    write(work/"targets.json",dict(modules=sorted(focus),reports=reports))
    accepted = accepted_parents(repo, context)
    previous_sha=None
    if previous is not None:
        previous_sha=digest(previous/"receipt.json")
        receipt=json.loads((previous/"receipt.json").read_text())
        archive=previous/"macos-evidence.tar.gz"
        assert receipt["context_matches"] and receipt["pristine"]==PRISTINE and receipt["uncovered"]==0
        assert digest(archive)==receipt["evidence_archive_sha256"]
        with tarfile.open(archive) as evidence:
            data=evidence.extractfile("coverage.json").read()
            assert hashlib.sha256(data).hexdigest()==receipt["coverage_sha256"]
            assert evidence.extractfile("pristine-context.txt").read()==context
            manifest=evidence.extractfile("frozen.json").read()
            assert hashlib.sha256(manifest).hexdigest()==receipt["freeze_sha256"]
            write(work/"previous-sources.json",{n:r["source"] for n,r in json.loads(manifest).items() if "source" in r})
            for record in json.loads(data).values():
                accepted[record["sha256"]]="previous receipt "+previous_sha
    for sha in base["objects"].values():
        accepted[sha]="fresh pristine"
    direct = sorted(set(focus) | {"Corelib.ssr.ssrunder","Stdlib.Arith.PeanoNat"} |
                    {n for n,rec in records.items() if rec["object"] not in accepted})
    write(work/"direct.json",direct)
    print(f"Frozen {len(records)} objects. {len(focus)} target modules, {len(direct)} direct kernel checks, {len(reports)} marked declarations.",flush=True)
    logfile = run(work,"reports",tool("rocq","repl","-q","-batch",*flags(frozen_maps),"-l",work/"reports.v"),work)
    matches = re.findall(r"^BEGIN (\S+)\s*\n(.*?)^END (\S+)\s*$",logfile.read_text(),re.M|re.S)
    assert [(a,b.strip(),c) for a,b,c in matches]==[(n,"Closed under the global context",n) for n in reports]
    checker = tool("rocq","check","-bytecode-compiler","yes","-o",*flags(frozen_maps))
    log = run(work,"candidate-kernel",[*checker,*[s for n in direct for s in ("-norec",n)]],work)
    seen, paths, footer = parse_kernel(log)
    assert seen==set(direct) and paths==set(physical) and footer==context
    coverage = {}
    for path in sorted(paths):
        name = physical[path]
        assert digest(path)==records[name]["object"]
        coverage[name] = dict(sha256=records[name]["object"], proof="direct" if name in seen else accepted[records[name]["object"]])
    assert len(coverage)==len(records) and set(focus)<=seen
    write(work/"coverage.json",coverage)
    result = dict(loaded=len(paths), direct=len(seen), prior_only=len(paths)-len(seen), uncovered=0, focus=len(focus),
                  reports=len(reports), pristine=PRISTINE, pristine_count=base["libraries"], context_sha256=base["context_sha256"],
                  context_matches=True, versions=PINS, parents={str(p):h for p,h in PARENTS.items()},
                  coverage_sha256=digest(work/"coverage.json"), freeze_sha256=digest(work/"frozen.json"),
                  target_sha256=digest(work/"targets.json"))
    if previous_sha is not None:
        result["previous_receipt_sha256"]=previous_sha
    write(work/"result.json",result)
    print(f"Checked {len(seen)} directly, {len(paths)-len(seen)} exact prior matches, all {len(reports)} reports closed.",flush=True)

def sealed_tar(path, files):
    expected = {}
    with tarfile.open(path,"w:gz",compresslevel=5) as archive:
        for name,src in files:
            assert name not in expected
            archive.add(src,arcname=name,recursive=False)
            expected[name]=digest(src)
    with tarfile.open(path) as archive:
        assert set(archive.getnames())==set(expected)
        for member in archive:
            assert hashlib.sha256(archive.extractfile(member).read()).hexdigest()==expected[member.name]

def seal(work, out):
    frozen=work/"frozen"
    result=json.loads((work/"result.json").read_text())
    records=json.loads((work/"frozen.json").read_text())
    targets=json.loads((work/"targets.json").read_text())
    inherited={}
    if (work/"previous-sources.json").is_file():
        inherited=json.loads((work/"previous-sources.json").read_text())
    sources=[]
    for name,rec in records.items():
        if "source" in rec:
            ns,unit=name.rsplit(".",1)
            src=frozen/ns/(unit+".v")
            assert digest(src)==rec["source"]
            if inherited.get(name)!=rec["source"] or name in targets["modules"]:
                sources.append((rec["path"],src))
    for ns in sorted({m.rsplit(".",1)[0] for m in targets["modules"]}):
        unit=next(m for m in targets["modules"] if m.rsplit(".",1)[0]==ns)
        sources.append((str(Path(records[unit]["path"]).with_name("dune")),frozen/ns/"dune"))
    out.mkdir(exist_ok=True,parents=True)
    source_pack=out/"sources.tar.gz"; evidence=out/"macos-evidence.tar.gz"
    sealed_tar(source_pack,sources)
    logfiles=[p for p in sorted(work.iterdir()) if p.is_file() and p.suffix in (".log",".json",".v",".txt",".tar")
              and not p.name.startswith("discovery-smoke")]
    sealed_tar(evidence,[(p.name,p) for p in logfiles])
    result.update(archived_source_count=sum(name.endswith(".v") for name,_ in sources),source_archive_sha256=digest(source_pack),evidence_archive_sha256=digest(evidence),
                  focus_roots=targets["modules"],closed=targets["reports"],project_source_count=len([r for r in records.values() if "source" in r]))
    write(out/"receipt.json",result)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase",choices=["pristine","candidate","seal"])
    parser.add_argument("repo",type=Path)
    parser.add_argument("work",type=Path)
    parser.add_argument("--output",type=Path,help="evidence directory for the seal phase")
    parser.add_argument("--default",type=Path,help="read-only registered Dune default directory for the candidate")
    parser.add_argument("--previous",type=Path,help="previous sealed compact-typing evidence directory for a supplement")
    parser.add_argument("--report",action="append",default=[],help="extra marked theorem for an explicitly selected module")
    parser.add_argument("--source-list",type=Path,help="frozen scope, one repository-relative .v per line; default all compact typing sources")
    parser.add_argument("--extra",action="append",default=[],help="additional registered .v relative to repository")
    args=parser.parse_args()
    args.work.mkdir(exist_ok=True)
    if args.phase=="pristine":
        pristine(args.repo.resolve(),args.work.resolve())
    elif args.phase=="seal":
        if not args.output:
            parser.error("seal requires --output")
        seal(args.work.resolve(),args.output.resolve())
    else:
        if not args.default:
            parser.error("candidate requires --default")
        candidate(args.repo.resolve(),args.work.resolve(),args.default.resolve(),args.extra,args.source_list,args.previous,args.report)
