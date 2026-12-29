"""Run five checks per certificate, optionally paired with check-small. Timings cover whole processes."""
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
    "consistency": ((731880, 334574427, 69386717), (731880, 16734023, 10917729)),
    "shared": ((16000, 17057182, 3296164), (16000, 10444721, 1268257)),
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


def measure(exe, name, data, paired):
    print(name, "XPR7 SHA-256", hashlib.sha256(data).hexdigest())
    times = [[], []]
    for i in range(5):
        order = (0, 1) if i % 2 == 0 else (1, 0)
        for j in (order if paired else (1,)):
            elapsed = invoke(exe, MODES[j], data, EXPECTED[name][j])
            times[j].append(elapsed)
            print(name, i + 1, MODES[j], *EXPECTED[name][j], f"{elapsed:.6f}", flush=True)
    new = statistics.median(times[1])
    if paired:
        old = statistics.median(times[0])
        print(f"{name} median seconds {old:.6f} {new:.6f} speedup {old/new:.4f}", flush=True)
    else:
        print(f"{name} median seconds {new:.6f}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--paired", action="store_true", help="also time the compact checker")
    args = parser.parse_args()
    exe = str(args.executable.resolve())
    proof = PROOF.read_bytes()
    serial = subprocess.check_output([exe, "convert"], input=proof)
    if hashlib.sha256(serial).hexdigest() != (
        "113f8067368ddf15a9943e43b23492a2ede529f9c7de986fb936a9808e350a34"
    ):
        raise RuntimeError("Unexpected serial stream")
    measure(exe, "consistency", proof, args.paired)
    shared = shared_file()
    measure(exe, "shared", shared, args.paired)
    for mode in (MODES if args.paired else MODES[1:]):
        invoke(exe, mode, shared[:-1] + b"\x01", None, accept=False)
    print("Rejected the altered shared target.")

    # Append a universe at rank 2,048. Its high bit forces all 812 words
    # to retain the full width. This is a count check outside the timings.
    header = b"Explicit PTSrk Proof Certificate v7\n"
    if not shared.startswith(header + bytes([26])):
        raise RuntimeError("Unexpected shared file header")
    wide = header + bytes([27]) + shared[len(header) + 1:] + bytes([0, 0x90, 0, 8, 0, 0])
    counts = (16240, 10687100, 1479271)
    invoke(exe, "check-combined", wide, counts)
    print("Accepted the full-width control", *counts)


if __name__ == "__main__":
    main()
