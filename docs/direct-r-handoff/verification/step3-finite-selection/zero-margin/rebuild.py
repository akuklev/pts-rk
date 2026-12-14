"""Rebuild the stopped R interpretation on the accepted Step 2 object closure."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("complete", type=Path, help="finite-branch receipt directory")
    parser.add_argument("joint", type=Path, help="accepted Step 2 transfer directory with maps.json")
    parser.add_argument("output", type=Path, help="new directory for the compatible objects and logs")
    args = parser.parse_args()
    src = Path(__file__).resolve().parents[5] / "theories/self_consistency/hw_transfer"
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    acceptance = json.loads((args.complete / "receipt.json").read_text())
    evidence = args.complete / "evidence.tar.gz"
    if digest(evidence) != acceptance["evidence"]["sha256"]:
        raise ValueError("Finite-branch evidence hash changed")
    with tarfile.open(evidence) as archive:
        stages = json.load(archive.extractfile("candidate/stages.json"))
    argv = stages[-1]["argv"]
    original = json.loads((args.joint / "maps.json").read_text())
    if not json.loads((args.joint / "result.json").read_text())["context_matches"]:
        raise ValueError("Joint proof context did not match pristine")
    paths = [(argv[i + 2], Path(argv[i + 1])) for i, t in enumerate(argv) if t == "-Q"]
    paths += [(name, Path(path)) for name, path in original.items()]
    objects = {}
    packages = {"HRealization": out / "HRealization", "Algebraic": out / "Algebraic"}
    for package, path in paths:
        if not path.is_dir():
            raise FileNotFoundError(path)
        packages[package] = out / package
        for obj in path.glob("*.vo"):
            objects[package, obj.stem] = obj
    for path in packages.values():
        path.mkdir()
    for (package, unit), obj in objects.items():
        (packages[package] / (unit + ".vo")).symlink_to(obj.resolve())
    flags = [t for name, path in sorted(packages.items()) for t in ("-Q", str(path), name)]
    rocq = Path(argv[0])
    env = dict(os.environ, PATH=str(rocq.parent) + ":" + os.environ["PATH"],
               OCAMLPATH=str(rocq.parent.parent / "lib"))
    completed = set()
    commands = []
    (out / "maps.json").write_text(json.dumps({k: str(v) for k, v in packages.items()}, indent=2))
    (out / "flags.json").write_text(json.dumps([str(rocq), *flags]))

    def compile_unit(package, unit, active):
        key = (package, unit)
        if key in active or key in completed:
            raise RuntimeError(f"Unresolved dependency cycle or changed assumptions at {key}")
        target = packages[package] / (unit + ".v")
        obj = target.with_suffix(".vo")
        candidates = [src / package / target.name]
        if key in objects:
            candidates.append(objects[key].with_suffix(".v"))
        source = next((p for p in candidates if p.is_file()), None)
        if source is None:
            raise FileNotFoundError(f"Source required to rebuild {package}.{unit}")
        shutil.copyfile(source, target)
        if obj.is_symlink():
            obj.unlink()
        while True:
            log = out / f"{len(commands):04}-{package}.{unit}.log"
            command = [str(rocq), "compile", "-q", *flags, str(target)]
            start = utc()
            with log.open("wb") as stream:
                result = subprocess.run(command, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
            end = utc()
            commands.append(dict(module=f"{package}.{unit}", start=start, end=end,
                                 exit=result.returncode, log=log.name, log_sha256=digest(log),
                                 source=str(source), source_sha256=digest(target)))
            with (out / "compile.jsonl").open("a") as stream:
                stream.write(json.dumps(commands[-1]) + "\n")
            if result.returncode == 0:
                completed.add(key)
                print(f"Checked {package}.{unit}", flush=True)
                return
            diagnostic = log.read_text()
            stale = re.search(r"Compiled library ([\w.]+) \(in file", diagnostic)
            if not stale:
                raise RuntimeError(f"{log}\n{diagnostic[-1500:]}")
            dependency = stale.group(1).rsplit(".", 1)
            compile_unit(*dependency, active | {key})

    compile_unit("HRealization", "HInterpretCertificate", set())
    compile_unit("Algebraic", "Actual", set())
    (out / "result.json").write_text(json.dumps(dict(completed=utc(), exit=0,
        compiled=len(completed), root="Algebraic.Actual.stopped",
        source_sha256=digest(src / "Algebraic/Actual.v"),
        object_sha256=digest(out / "Algebraic/Actual.vo")), indent=2) + "\n")


if __name__ == "__main__":
    main()
