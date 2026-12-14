"""Recheck the frozen working overlay against the source-mapped receiving audit.

Arguments are a passed receiving audit and a new working-audit --prepare-only
directory. The prepared snapshot and its generated audit remain the source of
truth. Only byte-identical, previously checked objects are eligible for reuse.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[4]
spec = importlib.util.spec_from_file_location("portable", ROOT / "tools/check-step2-handoff.py")
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


def read(path):
    return json.loads(path.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receiving", type=Path)
    parser.add_argument("prepared", type=Path)
    args = parser.parse_args()
    base, work = args.receiving.resolve(), args.prepared.resolve()
    original = read(base / "result.json")
    inputs = read(work / "inputs.json")
    overlay = read(work / "working-snapshot.json")
    if (original["status"] != "passed" or not original["recursive_footer_identical"]
            or overlay["base"] != original["revision"] or read(work / "result.json")["status"] != "prepared"
            or inputs["driver_sha256"] != driver.digest(ROOT / "tools/check-step2-handoff.py")):
        raise ValueError("receiving result, prepared snapshot or verifier identity mismatch")
    src = work / "current-sources"
    checked = base / "current-build/default"
    build = work / "checked-build"
    dest = build / "default"
    dest.mkdir(parents=True)
    env = os.environ.copy()
    pinned = Path(env.get("DIRECT_R_LOCAL_HOME", Path.home() / ".local/share/pts-rk-ci"))
    env.update(OPAMROOT=str(pinned / "opam"), OPAMSWITCH="pts-rk-ci",
               PATH=str(pinned / "bin") + os.pathsep + env["PATH"])
    checks = driver.Checks(work, env)
    versions = checks.run("recheck-versions", ["opam", "list", "--installed", "--color=never",
                          "--columns=name,version", "--short", *driver.PINNED], src)
    if versions.read_bytes() != (base / "versions.log").read_bytes():
        raise ValueError("pinned package set differs from receiving audit")
    rocq = checks.run("recheck-rocq", ["opam", "exec", "--", "rocq", "--version"], src)
    if rocq.read_bytes() != (base / "rocq-version.log").read_bytes():
        raise ValueError("Rocq differs from receiving audit")
    baseline_map = read(base / "current-source-map.json")
    audit = driver.LIBRARY / (driver.AUDIT + ".v")
    reused = 0
    for path, hashes in baseline_map.items():
        rel = Path(path)
        if rel == audit:
            continue
        if driver.digest(src / rel) != hashes["source_sha256"]:
            raise ValueError(f"new snapshot changed a previously built module: {rel}")
        vo = (checked / rel).with_suffix(".vo")
        if driver.digest(vo) != hashes["object_sha256"]:
            raise ValueError(f"receiving object changed: {vo}")
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        os.link(vo, out.with_suffix(".vo"))
        os.link(src / rel, out)
        reused += 1
    # The first three committed modules were outside the receiving audit closure.
    modules = ["ArithmeticFusedReturnedFrameChoice", "ArithmeticFusedObservedReturn", "ArithmeticFusedReturnedReset",
               "ArithmeticFusedSelectedResultCaptured", "ArithmeticFusedSelectedResultComponents",
               "ArithmeticFusedSelectedGuardedFormation", "ArithmeticFusedSelectedGuardedProduct",
               "ArithmeticFusedSelectedProductFrame", driver.AUDIT]
    libs = dest / "theories"
    mappings = [(libs, "PTSrk"), (libs / "Interpretation_of_R", "Interpretation_of_R"),
                (libs / "NormalizationComplexity", "PTSrk.NormalizationComplexity"),
                (libs / "self_consistency", "PTSrk.SelfConsistency")]
    compile_cmd = ["opam", "exec", "--", "rocq", "compile"]
    for physical, logical in mappings:
        compile_cmd.extend(["-Q", physical, logical])
    for mod in modules:
        rel = driver.LIBRARY / (mod + ".v")
        if (dest / rel).exists():
            raise ValueError(f"fresh compile would shadow an imported object: {rel}")
        shutil.copyfile(src / rel, dest / rel)
        log = checks.run("compile-" + mod, compile_cmd + [dest / rel], src)
    declarations = driver.endpoints(src)
    if declarations != inputs["declarations"]:
        raise ValueError("prepared manifest and declarations differ")
    reports = driver.coverage(log, declarations)
    driver.write_json(work / "closed-reports.json", reports)
    current_map = driver.source_map(src, build)
    driver.write_json(work / "current-source-map.json", current_map)
    # Rebuild pristine Ranks in the new directory, then recursively check both
    # roots with the unchanged portable checker and its project-path validation.
    pristine = work / "pristine-sources"
    pristine_build = work / "pristine-build"
    checks.run("pristine-build", ["opam", "exec", "--", "dune", "build", "--root", pristine,
               "--build-dir", pristine_build, "--cache=disabled", "--display=short", "--no-buffer",
               "-j", "2", "theories/Ranks.vo"], pristine)
    pristine_map = driver.source_map(pristine, pristine_build)
    driver.write_json(work / "pristine-source-map.json", pristine_map)
    pristine_footer, pristine_count = driver.kernel(checks, "pristine", pristine, pristine_build, "PTSrk.Ranks", ["PTSrk.Ranks"])
    prefix = "PTSrk.SelfConsistency."
    footer, count = driver.kernel(checks, "current", src, build, prefix + driver.AUDIT,
                                  [prefix + m for m in inputs["roots"] + [driver.AUDIT]])
    if footer != pristine_footer or footer != (base / "pristine-footer.txt").read_bytes():
        raise ValueError("complete recursive footer differs from pristine Ranks")
    result = dict(status="passed", revision=inputs["current_revision"], closed_reports=len(reports),
                  receiving_revision=original["revision"], reused_verified_objects=reused,
                  freshly_compiled=modules, recursive_footer_identical=True,
                  counts=dict(current=dict(built=len(current_map), recursively_checked=count),
                              pristine=dict(built=len(pristine_map), recursively_checked=pristine_count)))
    driver.write_json(work / "result.json", result)
    print(f"Passed {len(reports)} reports and recursively checked {count} libraries.", flush=True)


if __name__ == "__main__":
    main()
