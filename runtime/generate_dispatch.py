"""Generate runtime/src/small/dispatch.rs using Python 3.

Each sampled pattern contains the two input arities, output arities, and
wiring. Letters name output agents in order. Port zero is principal. The
first left + right entries give the new peers of the input boundary slots,
then each remaining entry joins two outputs. Only the complete shape is
matched at load time. The rule itself always supplies the output symbols.
"""

import argparse
from itertools import product
from pathlib import Path


OUTPUTS = "abcdefg"
PACKED_SYMBOLS = 3

# Common wiring from the consistency and shared-application traces. These
# samples determine which rules are specialized, never which ones can run.
PATTERNS = [
    (1, 1, [1, 1], "b1 a0 a1-b0"),
    (1, 1, [1], "a0 a1"),
    (2, 2, [2, 2], "a0 b0 a2 b2 a1-b1"),
    (2, 2, [2, 2], "b1 a0 b2 a2 a1-b0"),
    (1, 3, [2, 2], "b1 b2 a0 a2 a1-b0"),
    (5, 1, [5, 1, 1], "a1 a2 b0 c0 a5 a0 a3-b1 a4-c1"),
    (1, 5, [5, 1, 1], "a0 a1 a2 b0 c0 a5 a3-b1 a4-c1"),
    (1, 5, [5], "a0 a1 a2 a3 a4 a5"),
    (2, 2, [3], "a0 a1 a2 a3"),
    (1, 1, [1, 1], "a0 b1 a1-b0"),
    (1, 2, [2], "a1 a0 a2"),
    (2, 5, [6], "a1 a2 a0 a3 a4 a5 a6"),
    (1, 2, [1, 2], "b2 b1 a0 a1-b0"),
    (2, 1, [2, 1, 1], "b1 c1 a0 a1-b0 a2-c0"),
    (1, 5, [5, 1, 1, 1, 1], "a0 a1 a2 b0 d0 a5 a3-c1 a4-e1 b1-c0 d1-e0"),
    (1, 1, [1], "a1 a0"),
    (1, 6, [5, 2], "a1 a0 b2 a2 a3 b0 a5 a4-b1"),
    (2, 1, [1, 2, 1], "a0 c0 b2 a1-b0 b1-c1"),
    (2, 2, [2, 2], "b1 a2 b2 a0 a1-b0"),
    (1, 2, [2, 1], "a1 a0 b1 a2-b0"),
    (1, 3, [3, 1, 1], "a0 b1 c1 a3 a1-b0 a2-c0"),
    (1, 5, [5, 1, 1, 1, 1, 1, 1], "a0 a1 a2 b0 e0 a5 a3-d1 a4-g1 b1-c0 c1-d0 e1-f0 f1-g0"),
    (2, 1, [1, 1, 2], "a0 b0 c2 a1-c0 b1-c1"),
    (2, 2, [2, 2, 1], "b1 c1 a0 a2 a1-b0 b2-c0"),
    (0, 1, [0], "a0"),
    (1, 2, [2], "a0 a1 a2"),
    (1, 1, [5, 1, 1], "a0 a5 a1-b0 a2-c0 a3-b1 a4-c1"),
    (0, 5, [2, 0, 0, 1, 1, 1, 1], "a1 a2 d0 f0 a0 b0-e1 c0-g1 d1-e0 f1-g0"),
    (1, 6, [6, 1], "a0 a1 b1 a3 a4 a5 a6 a2-b0"),
    (1, 6, [6], "a0 a1 a2 a3 a4 a5 a6"),
    (2, 2, [2, 2], "b1 b2 a0 a2 a1-b0"),
    (1, 6, [5, 2], "a1 b1 a0 a2 a3 b0 a5 a4-b2"),
    (1, 4, [4, 1], "a0 b1 a2 a3 a4 a1-b0"),
    (2, 2, [2, 2], "b1 a0 a1 b2 a2-b0"),
    (2, 2, [2, 2], "b1 a1 a0 b2 a2-b0"),
    (2, 4, [5], "a1 a2 a0 a3 a4 a5"),
    (1, 2, [2, 1], "a0 a1 b1 a2-b0"),
    (2, 1, [1, 2], "b1 b2 a0 a1-b0"),
    (1, 3, [3, 1], "a0 b1 a2 a3 a1-b0"),
    (2, 1, [1, 2], "a0 b1 b2 a1-b0"),
    (4, 1, [4, 1, 1, 1, 1], "b1 c1 d1 e1 a0 a1-b0 a2-c0 a3-d0 a4-e0"),
    (0, 5, [2, 0, 0, 1, 1], "a1 a2 d0 e0 a0 b0-d1 c0-e1"),
    (1, 4, [4, 1, 1], "a0 b1 c1 a3 a4 a1-b0 a2-c0"),
    (1, 5, [4, 2], "a1 a0 b2 a2 b0 a4 a3-b1"),
    (2, 1, [2, 0, 2, 0, 2, 0, 2], "g1 a2 g0 a0-c2 a1-b0 c0-e2 c1-d0 e0-g2 e1-f0"),
    (1, 3, [3], "a0 a1 a2 a3"),
    (1, 6, [6], "a1 a0 a2 a3 a4 a5 a6"),
    (1, 3, [3], "a1 a0 a2 a3"),
    (1, 2, [1, 2], "b1 a0 b2 a1-b0"),
    (5, 1, [5, 1, 1, 1, 1, 1], "b1 c1 d1 e1 f1 a0 a1-b0 a2-c0 a3-d0 a4-e0 a5-f0"),
    (1, 6, [6, 1], "a0 b1 a2 a3 a4 a5 a6 a1-b0"),
    (1, 3, [3, 1], "a0 a1 b1 a3 a2-b0"),
    (1, 4, [4], "a0 a1 a2 a3 a4"),
    (7, 1, [7, 1, 1], "a1 a2 a3 c1 a5 a6 a7 a0 a4-b0 b1-c0"),
    (1, 2, [2, 1], "a0 b1 a2 a1-b0"),
    (2, 1, [1, 1, 2, 1], "c1 a1 c0 a0-b1 b0-d1 c2-d0"),
    (0, 2, [2, 0, 1], "a0 c1 a1-b0 a2-c0"),
    (1, 4, [4], "a1 a0 a2 a3 a4"),
    (0, 1, [0, 1, 1, 1], "c0 a0-b1 b0-d1 c1-d0"),
    (7, 1, [7, 1, 1, 1], "a0 b1 a3 d1 a5 a6 a7 a1 a2-b0 a4-c0 c1-d0"),
    (6, 1, [5, 2, 1, 1], "a0 b2 a2 a3 b0 a5 d1 a1-c0 a4-b1 c1-d0"),
    (1, 6, [6, 1], "a1 a0 b1 a3 a4 a5 a6 a2-b0"),
    (1, 5, [5, 1, 1, 1], "a0 b1 c1 d1 a4 a5 a1-b0 a2-c0 a3-d0"),
    (1, 5, [4, 2], "a1 b1 a0 a2 b0 a4 a3-b2"),
    (1, 5, [5], "a1 a0 a2 a3 a4 a5"),
    (2, 1, [2], "a1 a0 a2"),
    (1, 2, [2, 0, 2], "c0 c1 a2 a0-c2 a1-b0"),
    (1, 5, [5, 1, 1, 1], "a1 a0 b1 c1 d1 a5 a2-b0 a3-c0 a4-d0"),
    (6, 1, [6, 1], "a0 b1 a3 a4 a5 a6 a1 a2-b0"),
    (6, 1, [6], "a1 a2 a3 a4 a5 a6 a0"),
    (2, 1, [1, 2, 1], "c1 b2 a0 a1-b0 b1-c0"),
    (0, 2, [1], "a0 a1"),
    (0, 2, [2, 1, 0], "a2 a0 a1-b0 b1-c0"),
    (3, 1, [3, 1, 1, 1], "b1 c1 d1 a0 a1-b0 a2-c0 a3-d0"),
    (1, 4, [4, 1, 1], "a1 a0 b1 c1 a4 a2-b0 a3-c0"),
    (3, 1, [3, 1], "a1 b0 a3 a0 a2-b1"),
    (1, 6, [6, 1, 1], "a1 a0 b1 c1 a4 a5 a6 a2-b0 a3-c0"),
    (0, 5, [2, 0, 0], "a1 a2 b0 c0 a0"),
    (1, 5, [5, 1, 1, 1, 1], "a2 a0 a1 d1 a4 e1 a3-b0 a5-e0 b1-c0 c1-d0"),
    (2, 1, [2, 1, 1], "a2 a0 c1 a1-b0 b1-c0"),
    (1, 7, [7, 1, 1, 1], "a0 a1 a2 a3 b1 c1 d1 a7 a4-b0 a5-c0 a6-d0"),
    (1, 3, [3, 1], "a1 a0 b1 a3 a2-b0"),
    (0, 1, [1, 0], "a0 a1-b0"),
    (1, 5, [5, 1], "a0 b1 a2 a3 a4 a5 a1-b0"),
    (1, 6, [6, 1], "a1 a0 a2 a3 a4 b1 a6 a5-b0"),
    (1, 1, [1, 1, 1], "a0 c1 a1-b0 b1-c0"),
    (2, 2, [2, 1, 2], "b1 c1 c2 a0 a1-b0 a2-c0"),
    (2, 1, [2, 1], "b1 a2 a0 a1-b0"),
    (2, 1, [2, 1, 1, 1], "a0 b1 d1 a1-c0 a2-b0 c1-d0"),
    (1, 2, [2, 5, 1, 1], "b0 a1 a2 a0-b5 b1-c0 b2-d0 b3-c1 b4-d1"),
    (1, 1, [1, 1], "b0 a1 a0-b1"),
    (3, 3, [3, 2, 2], "b1 c1 a0 b2 c2 a3 a1-b0 a2-c0"),
    (5, 1, [4, 2, 1, 1], "a0 b2 a2 b0 a4 d1 a1-c0 a3-b1 c1-d0"),
    (1, 4, [4, 1], "a2 a0 a1 a3 b1 a4-b0"),
]


def encode(port):
    """Match Plan::compile. Output blocks start after the boundary."""
    return (OUTPUTS.index(port[0]) + 2) * 16 + int(port[1:])


def layout(left, right, outputs, text):
    peers = text.split()
    boundary = peers[:left + right]
    internal = [tuple(w.split("-")) for w in peers[left + right:]]
    ports = [f"{name}{k}" for name, arity in zip(OUTPUTS, outputs) for k in range(arity + 1)]
    endpoints = boundary + [p for wire in internal for p in wire]
    if (len(outputs) > len(OUTPUTS) or len(boundary) != left + right
            or sorted(ports) != sorted(endpoints)
            or any(len(w) != 2 or all(p[1:] == "0" for p in w) for w in internal)):
        raise ValueError(f"Bad wiring: {text}")
    # Input positions are smaller than all encoded output ports.
    wires = [(i, encode(p)) for i, p in enumerate(boundary)]
    wires += [sorted((encode(a), encode(b))) for a, b in internal]
    signature = sorted(256 * a + b for a, b in wires)
    return boundary, internal, signature


def reuse(inputs, outputs, boundary):
    """Prefer reusing equal-sized cells, then keeping their connections."""
    slots = [("left", k + 1) for k in range(inputs[0])]
    slots += [("right", k + 1) for k in range(inputs[1])]
    choices = [[None] + [side for side, size in zip(("left", "right"), inputs)
                        if size == n] for n in outputs]

    def assignments():
        for sources in product(*choices):
            reused = [name for name in sources if name]
            if len(set(reused)) != len(reused):
                continue
            plan = dict(zip(OUTPUTS, sources))
            moved = {i: p for i, p in enumerate(boundary)
                     if (plan[p[0]], int(p[1:])) != slots[i]}
            yield (len(reused), -len(moved)), plan, moved

    _, plan, moved = max(assignments(), key=lambda entry: entry[0])
    return slots, plan, moved


def offset(port):
    name, k = port[0], int(port[1:])
    return f"{name} + {k}" if k else f"PRINCIPAL | {name}"


def symbol(i):
    """Use the embedded labels first and read longer replacements from the rule."""
    if i < PACKED_SYMBOLS:
        return f"plan.symbol({i})"
    return f"rules.table[pair.rule as usize].agents[{i}].0"


def body(left, right, outputs, boundary, internal):
    slots, plan, moved = reuse((left, right), outputs, boundary)
    # A moved endpoint pointing back into either input can close a loop
    # or change a later boundary slot. Defer the whole rule before editing.
    for i in moved:
        side, k = slots[i]
        yield f"let x{i} = self.words[(pair.{side} + {k}) as usize];"
    if moved:
        tests = [f"pair.contains(x{i}, {left}, {right})" for i in moved]
        yield "if " + "\n    || ".join(tests) + " {"
        yield "    self.contract(rules, pair)?;"
        yield "    return Ok(None);"
        yield "}"

    for i, (name, source) in enumerate(plan.items()):
        if source:
            yield f"let {name} = pair.{source};"
            yield f"self.words[{name} as usize] = {symbol(i)};"
        else:
            yield f"let {name} = self.fast_allocate::<{outputs[i]}>({symbol(i)})?;"
    for side, size in [("left", left), ("right", right)]:
        if side not in plan.values():
            yield f"self.retire(pair.{side}, {size});"

    for a, b in internal:
        if a[1:] == "0":
            a, b = b, a
        yield f"self.link_aux({offset(a)}, {offset(b)});"

    # Exactly one external principal connection can yield a direct
    # successor. More than one goes through the normal active-pair queue.
    possible = []
    for i, peer in moved.items():
        if peer[1:] == "0":
            possible.append((i, peer[0]))
        else:
            yield f"self.link_aux({offset(peer)}, x{i});"
    if len(possible) == 1:
        i, name = possible[0]
        j = OUTPUTS.index(name)
        yield f"self.successor(rules, single, x{i}, {name}, {symbol(j)})"
    else:
        for i, name in possible:
            yield f"self.connect(rules, x{i}, PRINCIPAL | {name})?;"
        yield "Ok(None)"


def render():
    matches = {}
    cases = []
    for i, (a, b, arities, text) in enumerate(PATTERNS, 1):
        boundary, internal, signature = layout(a, b, arities, text)
        key = f"({a}, {b}, &{arities}, &{signature})"
        if key in matches or i >= 256:
            raise ValueError(f"Duplicate or excessive pattern: {key}")
        matches[key] = f"        {key} => {i},"
        cases.append(f"            {i} => {{")
        for line in body(a, b, arities, boundary, internal):
            cases.extend("                " + part for part in line.splitlines())
        cases.append("            }")
    return """// Generated by runtime/generate_dispatch.py. Do not edit by hand.
use super::{Net, Pair, Rules, PRINCIPAL};
use anyhow::Result;

""" + f"""pub(super) const MAX_OUTPUTS: usize = {len(OUTPUTS)};
pub(super) const PACKED_SYMBOLS: usize = {PACKED_SYMBOLS};
""" + """
#[rustfmt::skip]
pub(super) fn identify(a: usize, b: usize, arities: &[u8], wires: &[u16]) -> u8 {
    match (a, b, arities, wires) {
""" + "\n".join(matches.values()) + """
        _ => 0,
    }
}

impl Net {
    #[rustfmt::skip]
    #[inline(always)]
    pub(super) fn apply(&mut self, rules: &Rules, pair: Pair, single: bool) -> Result<Option<Pair>> {
        let plan = rules.plans[pair.rule as usize];
        match plan.0 as u8 {
""" + "\n".join(cases) + """
            _ => {
                self.contract(rules, pair)?;
                Ok(None)
            }
        }
    }
}
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if dispatch.rs is stale")
    dest = Path(__file__).parent / "src/small/dispatch.rs"
    if parser.parse_args().check:
        if dest.read_text() != render():
            raise SystemExit("Run python3 runtime/generate_dispatch.py")
    else:
        dest.write_text(render())
    print(f"{len(PATTERNS)} specialized wiring patterns")
