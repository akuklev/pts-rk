"""Exercise the shipped DoubleS translator with a new, scoped input and an explicit H candidate."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

binary_dir, runtime, destination = map(Path, sys.argv[1:])
destination.mkdir(parents=True, exist_ok=False)
phi = destination / "phi"
# Two unbounded variables followed by z <= w. The final equality refers to p.
phi.write_text("(all (all (all (imp (rel2 0 (var 0) (var 1)) (eq (var 2) (var 2))))))\n")
steps = []

def run(program, *args, expected=0):
    command = [str(runtime), str(binary_dir / program), *map(str, args)]
    result = subprocess.run(command, capture_output=True, text=True, timeout=120)
    steps.append(dict(command=command, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
    (destination / "commands.json").write_text(json.dumps(steps, indent=2) + "\n")
    if result.returncode != expected:
        raise RuntimeError(steps[-1])

def parse(text):
    stack = [[]]
    for word in re.findall(r"\(|\)|[^\s()]+", text):
        if word == "(":
            frame = []
            stack[-1].append(frame)
            stack.append(frame)
        elif word == ")":
            stack.pop()
        else:
            stack[-1].append(word)
    assert len(stack) == len(stack[0]) == 1
    return stack[0][0]

def render(node):
    return "(" + " ".join(map(render, node)) + ")" if isinstance(node, list) else node

def certificate(theory, target):
    lines = []
    def justify(p, reason):
        lines.append([p, reason])
        return str(len(lines) - 1)
    def prove(p):
        if p[0] == "all":
            return justify(p, ["gen", prove(p[1])])
        if p[0] == "imp":
            _, guard, body = p
            old = prove(body)
            implication = justify(["imp", body, p], ["ax", ["k", body, guard]])
            return justify(p, ["mp", implication, old])
        assert p == ["eq", ["var", "2"], ["var", "2"]]
        return justify(p, ["ax", ["eq_refl", p[1]]])
    prove(target)
    path = destination / (theory + ".proof")
    path.write_text(render(["proof", theory, target, lines]) + "\n")
    return path

ea_target, h_target = destination / "DoubleS", destination / "Nat0"
run("hw-translate", "ea-source", "2S", phi, ea_target)
run("hw-translate", "nat-target", "0", phi, h_target)
ea = certificate("EA", parse(ea_target.read_text()))
h = certificate("H", parse(h_target.read_text()))
output = destination / "returned.proof"
run("hw-checker", ea)
run("hw-translate", "ea-proof", "2S", phi, ea, output, "--candidate", "0", h)
run("hw-checker", output)
assert parse(output.read_text()) == parse(h.read_text())
# Ask for the same formula over the wrong cut. The check must reject the EA target.
run("hw-translate", "ea-proof", "S", phi, ea, destination / "wrong.proof", expected=1)
assert "source proof target differs" in (steps[-1]["stdout"] + steps[-1]["stderr"])
pins = {p.name: dict(bytes=p.stat().st_size, sha256=hashlib.file_digest(p.open("rb"), "sha256").hexdigest())
        for p in (phi, ea_target, h_target, ea, h, output, binary_dir / "hw-checker", binary_dir / "hw-translate")}
(destination / "hashes.json").write_text(json.dumps(pins, indent=2) + "\n")
print(steps[-3]["stdout"].strip(), steps[-2]["stdout"].strip(), sep="\n")
