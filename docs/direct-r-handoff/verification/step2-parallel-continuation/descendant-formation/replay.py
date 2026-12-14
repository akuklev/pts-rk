"""Rebuild the extracted occurrence-recovery snapshot with the pinned Rocq switch."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def run(args, cwd, log):
    with log.open("wb") as stream:
        subprocess.run(args, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, check=True)


def check_phase(source, names, roots, jobs, output, phase):
    units = [source / ns / (unit + ".v") for ns, unit in names]
    mounts = [part for ns in sorted({ns for ns, _ in names})
              for part in ("-Q", ns, ns)]
    project = source / "_CoqProject"
    project.write_text("\n".join([*(" ".join(mounts[i:i+3]) for i in range(0, len(mounts), 3)),
                                  *(str(p.relative_to(source)) for p in units)]) + "\n")
    run(["rocq", "makefile", "-f", project.name, "-o", "Makefile.rocq"], source,
        output / (phase + "-configure.log"))
    run(["make", "-f", "Makefile.rocq", "-j", str(jobs)], source, output / (phase + "-build.log"))
    log = output / (phase + "-kernel.log")
    run(["rocq", "check", "-o", "-bytecode-compiler", "yes", *mounts, *roots], source, log)
    data = log.read_bytes()
    checked = {s.decode() for s in re.findall(rb"^Checking library: (\S+)\s*$", data, re.M)}
    required = {ns + "." + unit for ns, unit in names}
    if not required <= checked or b"Modules were successfully checked" not in data:
        raise ValueError(f"{phase} kernel coverage is incomplete")
    return mounts, data[data.index(b"CONTEXT SUMMARY"):], len(checked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, help="directory containing extracted manifest.json")
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    base = args.snapshot.resolve()
    manifest = json.loads((base / "manifest.json").read_text())
    output = base / "replay-evidence"
    output.mkdir()
    source = base / "source"
    names = [name.rsplit(".", 1) for name in manifest["kernel_order"]]
    for ns, unit in names:
        data = (source / ns / (unit + ".v")).read_bytes()
        if hashlib.sha256(data).hexdigest() != manifest["pairs"][ns + "." + unit]["source"]:
            raise ValueError(f"source hash mismatch for {ns}.{unit}")
    upstream = base / "upstream"
    pristine = [("PTSrk", p.stem) for p in (upstream / "PTSrk").glob("*.v")]
    _, context, baseline = check_phase(upstream, pristine, ["PTSrk.Ranks"], args.jobs, output, "pristine")
    mounts, candidate, checked = check_phase(source, names, [manifest["root"]], args.jobs, output, "candidate")
    reports = output / "reports.log"
    run(["rocq", "repl", "-q", "-batch", *mounts, "-l", str(base / "probe.v")], source, reports)
    if candidate != context or reports.read_bytes().count(b"Closed under the global context") != 4:
        raise ValueError("the candidate context or the four marked reports differ")
    print(f"{checked} candidate libraries, {baseline} pristine libraries, four closed reports")


if __name__ == "__main__":
    main()
