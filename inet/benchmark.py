"""Run five paired checks per certificate. Timings cover whole processes."""
import argparse
import hashlib
import re
import statistics
import subprocess
import time
from pathlib import Path

PROOF = Path(__file__).resolve().parents[1] / "explicit/examples/consistency.xpr"
MODES = ("check-small", "check-combined")
# Expected (stream bits, interactions, rounds) for each machine.
EXPECTED = {
    "consistency": ((731880, 334574427, 69386717), (731880, 36476267, 32167176)),
    "shared": ((16000, 17057182, 3296164), (16000, 16281941, 2323583)),
}


def shared_file():
    # Declare two identities, then check c1 (c0 U) : U → U in 24 entries.
    prefix = bytes([
        26, 0,0,1,0,1,0,3,1,1,3,4,1,0,1,1,8,4,0,0,4,1,0,1,1,
        0,0,0,0,4,1,0,3,4,0,0,0,0,8,4,4,0,0,0,0,4,0,0,0,0,
    ])
    calls = bytes([0,0,7,0,7,1,8,4,0,0,0,0])
    return b"Explicit PTSrk Proof Certificate v7\n" + prefix + 24 * calls


def invoke(exe, mode, data, expected, accept=True):
    start = time.perf_counter()
    proc = subprocess.run([exe, mode], input=data, capture_output=True)
    wall = time.perf_counter() - start
    verdict = b"accept\n" if accept else b"reject\n"
    if proc.returncode != int(not accept) or proc.stdout != verdict:
        raise RuntimeError((mode, proc.returncode, proc.stdout, proc.stderr))
    match = re.match(rb"(\d+) bits, (\d+) interactions, (\d+) rounds,", proc.stderr)
    if not match or (expected and tuple(map(int, match.groups())) != expected):
        raise RuntimeError((mode, proc.stderr))
    return wall


def compare(exe, name, data):
    print(name, "XPR7 SHA-256", hashlib.sha256(data).hexdigest())
    times = [[], []]
    for i in range(5):
        for j in ((0, 1) if i % 2 == 0 else (1, 0)):
            elapsed = invoke(exe, MODES[j], data, EXPECTED[name][j])
            times[j].append(elapsed)
            print(name, i + 1, MODES[j], *EXPECTED[name][j], f"{elapsed:.6f}", flush=True)
    old, new = map(statistics.median, times)
    print(f"{name} median seconds {old:.6f} {new:.6f} speedup {old/new:.4f}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    exe = str(parser.parse_args().executable.resolve())
    proof = PROOF.read_bytes()
    serial = subprocess.check_output([exe, "convert"], input=proof)
    if hashlib.sha256(serial).hexdigest() != (
        "113f8067368ddf15a9943e43b23492a2ede529f9c7de986fb936a9808e350a34"
    ):
        raise RuntimeError("Unexpected serial stream")
    compare(exe, "consistency", proof)
    shared = shared_file()
    compare(exe, "shared", shared)
    for mode in MODES:
        invoke(exe, mode, shared[:-1] + b"\x01", None, accept=False)
    print("Both machines rejected the altered shared target.")


if __name__ == "__main__":
    main()
