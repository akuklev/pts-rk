"""Replay from frozen sources. A verified rounds audit can supply matching objects."""
import concurrent.futures
import datetime
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

root = Path.cwd()
src = root/"src"
obj = root/"objects"
logs = root/"logs"
obj.mkdir()
logs.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def save(p, data):
    p.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
def run(key, argv):
    log = logs/(key+".log")
    now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
    start = now()
    with log.open("wb") as out:
        result = subprocess.run(argv,stdout=out,stderr=subprocess.STDOUT)
    save(log.with_suffix(".json"),dict(argv=list(map(str,argv)),start=start,end=now(),exit=result.returncode,log_sha256=sha(log)))
    if result.returncode:
        raise RuntimeError(key+"\n"+log.read_text()[-2000:])
    return log.read_text()
man = json.loads((root/"manifest.json").read_text())
assert man["sources"] == {str(p.relative_to(src)):sha(p) for p in src.rglob("*.v")}
graph = man["dependencies"]
run("packages", ["opam","list","--installed","--columns=name,version","--short","--color=never"])
version = run("version", ["rocq","--version"])
cached = {}
base_digest = None
if len(sys.argv) == 2 and sys.argv[1] == "--registered":
    for path, (physical, digest) in json.loads((root/"registered.json").read_text()).items():
        artifact = Path(physical)
        assert sha(artifact) == digest
        cached[path] = artifact
elif len(sys.argv) > 1:
    base = Path(sys.argv[1]).resolve()
    receipt = json.loads((base/"receipt.json").read_text())
    assert receipt["identical_context"]
    for name in ["objects","roots","staged"]:
        assert sha(base/(name+".json")) == receipt[name+"_sha256"]
    prior_src = json.loads((base/"staged.json").read_text())
    prior_obj = json.loads((base/"objects.json").read_text())
    base_digest = sha(base/"receipt.json")
    assert base_digest == "7f840c4a3c62d9b7c2006ae972f32a8d9ebc1c2ecb32ef5ddd8391be63a53ebc"
    for path, digest in prior_obj.items():
        artifact = base/"build/default"/Path(path).with_suffix(".vo")
        assert sha(artifact) == digest
        if prior_src[path] == man["sources"].get(path):
            cached[path] = artifact
args = []
for directory in sorted(src.iterdir()):
    (obj/directory.name).mkdir()
    args += ["-R" if directory.name == "PTSrk" else "-Q",obj/directory.name,directory.name]
reused = set()
done = set()
objects = {}
def build(key):
    lib, unit = key.rsplit(".",1)
    rel = lib+"/"+unit+".v"
    target = (obj/rel).with_suffix(".vo")
    if rel in cached and all(d in reused for d in graph[key]):
        target.symlink_to(cached[rel])
        return True
    source = obj/rel
    source.write_bytes((src/rel).read_bytes())
    run(key, ["rocq","compile","-q",*args,source])
    return False
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    pending = set(graph)
    active = {}
    while pending or active:
        ready = [k for k in sorted(pending) if set(graph[k]) <= done]
        for key in ready:
            pending.remove(key)
            active[pool.submit(build,key)] = key
        if not active:
            raise ValueError("cyclic imports")
        finished, _ = concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
        for future in finished:
            key = active.pop(future)
            if future.result():
                reused.add(key)
            done.add(key)
            if len(done)%100 == 0:
                print(len(done),len(reused),"complete / reused",flush=True)
for p in obj.rglob("*.vo"):
    objects[str(p.relative_to(obj))]=sha(p)
save(root/"objects.json",objects)
probe, pristine = man["roots"]
report = (logs/(probe+".log")).read_text()
expected = re.findall(r"^Print Assumptions ([\w.]+)\.",(src/"PropagationAudit/Probe.v").read_text(),re.M)
closed = re.findall(r"^BEGIN ([\w.]+)\nClosed under the global context\nEND \1$",report,re.M)
assert closed == expected
counts = {}
context = []
pristine_dir = root/"pristine"
pristine_dir.mkdir()
pristine_args = ["-R",pristine_dir,"PTSrk"]
pristine_units = set()
def compile_pristine(key):
    if key in pristine_units:
        return
    for dep in graph[key]:
        compile_pristine(dep)
    library,unit = key.rsplit(".",1)
    assert library == "PTSrk"
    dest = pristine_dir/(unit+".v")
    dest.write_bytes((src/library/dest.name).read_bytes())
    run("pristine-"+unit,["rocq","compile","-q",*pristine_args,dest])
    pristine_units.add(key)
compile_pristine(pristine)
for label, key, bindings in [("pristine",pristine,pristine_args),("candidate",probe,args)]:
    raw = run(label,["rocq","check","-o","-bytecode-compiler","yes",*bindings,key])
    checked = set(re.findall(r"^Checking library: (\S+)\s*$",raw,re.M))
    assert "Modules were successfully checked" in raw and key in checked
    if label=="candidate":
        assert set(graph) <= checked, sorted(set(graph)-checked)
    context.append(raw[raw.index("CONTEXT SUMMARY"):])
    counts[label] = len(checked)
assert context[0] == context[1]
(root/"context.txt").write_text(context[0])
save(root/"receipt.json",dict(host=platform.node(),platform=platform.platform(),version=version.strip(),base=base_digest,
  source_modules=len(graph),reused_objects=len(reused),compiled=len(graph)-len(reused),fresh_pristine=len(pristine_units),closed=closed,checked=counts,
  identical_context=True,inputs_sha256=sha(root/"manifest.json"),objects_sha256=sha(root/"objects.json"),worker_sha256=sha(root/"worker.py")))
print("verified",counts,flush=True)

