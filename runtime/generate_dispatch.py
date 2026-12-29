"""Generate the small and tagged Rust dispatchers from one list of wiring patterns.

Each sampled pattern contains the two input arities, output arities, and
wiring. Letters name output agents in order. Port zero is principal. The
first left + right entries give the new peers of the input boundary slots,
then each remaining entry joins two outputs. A pair of reciprocal @k
entries splices slots together by index. Only the complete shape is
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
    (1, 1, [1], "a0 a1"),
    (1, 1, [1, 1], "b1 a0 a1-b0"),
    (1, 2, [2, 1, 1], "a0 b0 c0 a1-b1 a2-c1"),
    (1, 2, [2], "a0 a1 a2"),
    (2, 1, [2, 1, 1], "b0 c0 a0 a1-b1 a2-c1"),
    (1, 5, [5, 3], "a0 b0 b1 a3 a4 a5 a1-b2 a2-b3"),
    (1, 1, [1, 1], "a0 b1 a1-b0"),
    (1, 2, [2], "a1 a0 a2"),
    (2, 1, [2, 1, 1], "b1 c1 a0 a1-b0 a2-c0"),
    (1, 1, [1], "a1 a0"),
    (1, 2, [1, 2], "b2 b1 a0 a1-b0"),
    (1, 2, [2, 1, 1, 1, 1], "a0 b0 d0 a1-c1 a2-e1 b1-c0 d1-e0"),
    (1, 3, [2, 2], "b1 b2 a0 a2 a1-b0"),
    (2, 2, [2, 2], "a0 b0 a2 b2 a1-b1"),
    (2, 2, [2, 2], "b1 a0 b2 a2 a1-b0"),
    (2, 1, [1, 2, 1], "a0 c0 b2 a1-b0 b1-c1"),
    (1, 3, [3, 1], "a0 a1 b1 a3 a2-b0"),
    (2, 2, [3], "a0 a1 a2 a3"),
    (1, 2, [2, 1], "a1 a0 b1 a2-b0"),
    (1, 3, [3, 1, 1], "a0 b1 c1 a3 a1-b0 a2-c0"),
    (1, 2, [2, 1, 1, 1, 1, 1, 1], "a0 b0 e0 a1-d1 a2-g1 b1-c0 c1-d0 e1-f0 f1-g0"),
    (1, 1, [2, 1, 1, 2], "a0 d0 a1-b1 a2-c1 b0-d1 c0-d2"),
    (2, 1, [1, 1, 2], "a0 b0 c2 a1-c0 b1-c1"),
    (0, 1, [0], "a0"),
    (0, 3, [0, 2, 0], "b0 a0 b1 b2-c0"),
    (1, 6, [6, 1], "a0 a1 b1 a3 a4 a5 a6 a2-b0"),
    (1, 6, [6], "a0 a1 a2 a3 a4 a5 a6"),
    (0, 2, [0, 0, 1, 1, 1, 1], "c0 e0 a0-d1 b0-f1 c1-d0 e1-f0"),
    (1, 4, [4, 1], "a0 b1 a2 a3 a4 a1-b0"),
    (2, 2, [2, 2], "b1 a0 a1 b2 a2-b0"),
    (1, 2, [2, 1], "a0 a1 b1 a2-b0"),
    (1, 3, [3, 1], "a0 b1 a2 a3 a1-b0"),
    (5, 1, [3, 3, 5, 3], "a0 a1 c3 c4 c5 c0 a2-b0 a3-b1 b2-d0 b3-d1 c1-d2 c2-d3"),
    (2, 1, [1, 2], "a0 b1 b2 a1-b0"),
    (2, 1, [1, 2], "b1 b2 a0 a1-b0"),
    (2, 2, [2, 2], "b1 a2 b2 a0 a1-b0"),
    (1, 4, [4, 3], "a0 b0 b1 a3 a4 a1-b2 a2-b3"),
    (4, 1, [4, 1, 1, 1, 1], "b1 c1 d1 e1 a0 a1-b0 a2-c0 a3-d0 a4-e0"),
    (2, 2, [2, 2], "b1 a1 a0 b2 a2-b0"),
    (1, 4, [4, 1, 1], "a0 b1 c1 a3 a4 a1-b0 a2-c0"),
    (1, 4, [4], "a1 a2 a0 a3 a4"),
    (7, 1, [7, 1, 1], "a1 a2 a3 c1 a5 a6 a7 a0 a4-b0 b1-c0"),
    (1, 3, [3], "a1 a0 a2 a3"),
    (0, 2, [0, 0, 1, 1], "c0 d0 a0-c1 b0-d1"),
    (1, 6, [6], "a1 a0 a2 a3 a4 a5 a6"),
    (7, 1, [7, 1, 1, 1], "a0 b1 a3 d1 a5 a6 a7 a1 a2-b0 a4-c0 c1-d0"),
    (1, 2, [1, 2], "b1 a0 b2 a1-b0"),
    (1, 4, [4], "a1 a0 a2 a3 a4"),
    (5, 1, [5, 1, 1, 1, 1, 1], "b1 c1 d1 e1 f1 a0 a1-b0 a2-c0 a3-d0 a4-e0 a5-f0"),
    (1, 4, [4], "a2 a0 a1 a3 a4"),
    (1, 6, [6, 1], "a0 b1 a2 a3 a4 a5 a6 a1-b0"),
    (1, 2, [2, 1], "a0 b1 a2 a1-b0"),
    (2, 1, [1, 1, 2, 1], "c1 a1 c0 a0-b1 b0-d1 c2-d0"),
    (1, 4, [4], "a0 a1 a2 a3 a4"),
    (0, 1, [0, 1, 1, 1], "c0 a0-b1 b0-d1 c1-d0"),
    (0, 2, [2, 0, 1], "a0 c1 a1-b0 a2-c0"),
    (1, 5, [5, 1, 1, 1], "a0 b1 c1 d1 a4 a5 a1-b0 a2-c0 a3-d0"),
    (1, 6, [6, 1], "a1 a0 b1 a3 a4 a5 a6 a2-b0"),
    (6, 1, [6, 1], "a0 b1 a3 a4 a5 a6 a1 a2-b0"),
    (1, 5, [5], "a1 a0 a2 a3 a4 a5"),
    (2, 1, [2], "a1 a2 a0"),
    (1, 5, [5, 1, 1, 1], "a1 a0 b1 c1 d1 a5 a2-b0 a3-c0 a4-d0"),
    (6, 1, [6], "a1 a2 a3 a4 a5 a6 a0"),
    (2, 1, [1, 2, 1], "c1 b2 a0 a1-b0 b1-c0"),
    (1, 1, [1, 1], "a0 b0 a1-b1"),
    (2, 1, [2], "a1 a0 a2"),
    (2, 2, [2, 2], "b2 a0 b1 a2 a1-b0"),
    (2, 2, [2, 2], "a0 b2 b1 a1 a2-b0"),
    (0, 2, [1], "a0 a1"),
    (0, 2, [2, 1, 0], "a2 a0 a1-b0 b1-c0"),
    (3, 1, [3, 1, 1, 1], "b1 c1 d1 a0 a1-b0 a2-c0 a3-d0"),
    (1, 1, [1, 1], "b0 a0 a1-b1"),
    (1, 4, [4, 1, 1], "a1 a0 b1 c1 a4 a2-b0 a3-c0"),
    (1, 2, [2, 1, 1, 2, 1, 2], "a0 f2 d0 a1-b1 a2-c1 b0-e1 c0-f1 d1-e0 d2-f0"),
    (1, 6, [6, 1, 1], "a1 a0 b1 c1 a4 a5 a6 a2-b0 a3-c0"),
    (0, 2, [0, 0], "a0 b0"),
    (1, 4, [4], "a2 a1 a0 a3 a4"),
    (2, 1, [2, 1, 1], "a2 a0 c1 a1-b0 b1-c0"),
    (1, 5, [5, 1, 1, 1, 1], "a2 a0 a1 d1 a4 e1 a3-b0 a5-e0 b1-c0 c1-d0"),
    (0, 5, [3, 0, 3], "a0 c2 a2 c1 c3 a1-b0 a3-c0"),
    (1, 7, [7, 1, 1, 1], "a0 a1 a2 a3 b1 c1 d1 a7 a4-b0 a5-c0 a6-d0"),
    (1, 3, [3, 1], "a1 a0 b1 a3 a2-b0"),
    (0, 1, [1, 0], "a0 a1-b0"),
    (1, 5, [5, 1], "a0 b1 a2 a3 a4 a5 a1-b0"),
    (1, 1, [1, 1, 1], "a0 c1 a1-b0 b1-c0"),
    (2, 1, [2, 1], "b1 a2 a0 a1-b0"),
    (1, 3, [3], "a0 a1 a2 a3"),
    (2, 1, [2, 1, 1, 1], "a0 b1 d1 a1-c0 a2-b0 c1-d0"),
    (3, 3, [3, 2, 2], "b1 c1 a0 b2 c2 a3 a1-b0 a2-c0"),
    (4, 1, [3, 3, 4, 3], "a0 a1 c3 c4 c0 a2-b0 a3-b1 b2-d0 b3-d1 c1-d2 c2-d3"),
    (1, 4, [4, 1], "a2 a0 a1 a3 b1 a4-b0"),
    (4, 1, [7, 0, 0, 1, 2], "a0 a5 e2 a7 a1 a2-b0 a3-c0 a4-d0 a6-e0 d1-e1"),
    (0, 2, [2, 1, 0], "b1 a0 a1-b0 a2-c0"),
    (1, 5, [5, 1, 1, 1, 1, 1, 1], "a0 a1 a2 b0 e0 a5 a3-d1 a4-g1 b1-c0 c1-d0 e1-f0 f1-g0"),
]


# The tagged engine follows consecutive occurrences of the most frequent
# patterns without returning to the main match. Other patterns share a
# separate dispatch function to keep the loop body small.
REPEATED = 25
TAGGED_PATTERNS = PATTERNS + [
    (2, 3, [2], "@3 a2 a0 @0 a1"),
    (2, 3, [2], "a1 @3 a0 @1 a2"),
    (2, 3, [2], "@3 a2 a1 @0 a0"),
    (0, 2, [], "@1 @0"),
    (1, 5, [5], "a2 a1 a0 a3 a4 a5"),
    (2, 2, [3], "a1 a2 a0 a3"),
    (4, 1, [4], "a1 a2 a3 a4 a0"),
    (0, 3, [2], "a0 a1 a2"),
    (0, 5, [4], "a0 a1 a2 a3 a4"),
    (7, 1, [7], "a0 a2 a3 a4 a5 a6 a7 a1"),
    (2, 2, [3], "a1 a0 a2 a3"),
    (2, 3, [4], "a1 a2 a0 a3 a4"),
    (1, 1, [1, 1], "a1 b0 a0-b1"),
    (1, 6, [6, 1], "a1 a0 a2 a3 a4 b1 a6 a5-b0"),
    (1, 2, [2, 1, 1], "c1 a2 a0 a1-b0 b1-c0"),
    (1, 2, [2, 1, 1], "b1 c1 a0 a1-b0 a2-c0"),
    (2, 1, [1, 1, 2], "a0 b0 c0 a1-c1 b1-c2"),
    (1, 3, [3, 1, 1, 1], "a0 b1 c1 d1 a1-b0 a2-c0 a3-d0"),
    (0, 6, [5], "a0 a1 a2 a3 a4 a5"),
    (1, 5, [5], "a0 a1 a2 a3 a4 a5"),
    (3, 1, [3, 1], "b1 a2 a3 a0 a1-b0"),
    (5, 1, [5, 1, 1, 1], "b1 c1 d1 a4 a5 a0 a1-b0 a2-c0 a3-d0"),
    (1, 3, [3, 1], "a0 a1 a2 b1 a3-b0"),
    (1, 1, [1, 1, 1, 1], "a0 d1 a1-b0 b1-c0 c1-d0"),
    (1, 3, [3], "a2 a0 a1 a3"),
    (0, 1, [0, 1, 1], "b0 a0-c1 b1-c0"),
    (1, 5, [5, 1, 1, 1], "a2 a0 a1 b1 c1 d1 a3-b0 a4-c0 a5-d0"),
    (1, 8, [8], "a1 a0 a2 a3 a4 a5 a6 a7 a8"),
    (1, 8, [8], "a2 a1 a0 a3 a4 a5 a6 a7 a8"),
    (1, 7, [7], "a1 a0 a2 a3 a4 a5 a6 a7"),
    (1, 8, [8, 1], "a3 a0 a1 a2 a4 a5 a6 a7 b1 a8-b0"),
    (1, 8, [8], "a3 a1 a2 a0 a4 a5 a6 a7 a8"),
    (1, 5, [5, 1], "a1 b1 a3 a0 a4 a5 a2-b0"),
    (0, 7, [5, 2], "a0 a1 a2 b1 b2 a4 a5 a3-b0"),
    (0, 6, [5], "a1 a2 a0 a3 a4 a5"),
    (5, 1, [6, 1, 0], "a0 a3 a4 a5 a6 b1 a1-b0 a2-c0"),
    (2, 2, [2, 2, 1], "c1 a0 b2 a2 a1-b0 b1-c0"),
    (1, 5, [6, 1, 0], "a4 a1 a2 b1 a0 a6 a3-b0 a5-c0"),
    (2, 3, [2, 2, 2], "c2 a0 c1 b2 a2 a1-b0 b1-c0"),
    (2, 2, [2, 0], "b0 a0 a1 a2"),
    (0, 2, [1], "a1 a0"),
    (0, 1, [1, 1, 0], "a0 a1-b0 b1-c0"),
    (2, 2, [1, 3], "b1 b2 a0 b3 a1-b0"),
    (0, 4, [3], "a0 a1 a2 a3"),
    (1, 1, [1, 1, 1, 1], "a1 c0 a0-b1 b0-d1 c1-d0"),
    (1, 4, [5, 2], "a0 a1 b2 a3 a5 a2-b1 a4-b0"),
    (1, 4, [5, 2], "a0 b1 a1 a3 a5 a2-b2 a4-b0"),
    (1, 1, [1, 1, 1], "a0 c0 a1-b1 b0-c1"),
    (3, 1, [3], "a1 a2 a3 a0"),
    (2, 1, [2, 1, 1], "a1 a2 b0 a0-c1 b1-c0"),
    (1, 2, [2], "a2 a1 a0"),
    (1, 3, [3, 1], "a1 b0 a2 a3 a0-b1"),
    (6, 1, [6, 1], "a0 a2 a3 a4 b1 a6 a1 a5-b0"),
    (2, 4, [5], "a0 a1 a2 a3 a4 a5"),
    (2, 3, [2, 2, 2], "b2 c2 b1 c1 a0 a1-b0 a2-c0"),
    (1, 1, [1, 1, 1], "c0 b1 a0-c1 a1-b0"),
    (0, 4, [2, 0, 3], "a0 c2 c1 c3 a1-b0 a2-c0"),
    (2, 3, [4], "a1 a0 a2 a3 a4"),
    (2, 6, [1, 7], "a0 b1 b2 b3 b4 b5 b6 b7 a1-b0"),
    (2, 3, [4], "a0 a1 a2 a3 a4"),
    (1, 1, [1, 1, 1], "a0 b1 a1-c0 b0-c1"),
    (2, 3, [2, 1, 2, 2], "c2 d2 c1 d1 a0 a1-b0 a2-d0 b1-c0"),
    (0, 4, [1, 3], "b1 a0 b2 b3 a1-b0"),
    (1, 1, [1, 1, 1], "a0 b0 a1-c1 b1-c0"),
    (1, 3, [3], "a1 a2 a0 a3"),
    (1, 6, [6, 1], "b0 a1 a2 a3 a4 a5 a6 a0-b1"),
    (2, 4, [1, 5], "a0 b2 b1 b3 b4 b5 a1-b0"),
    (2, 5, [3, 2, 3, 1], "a1 c1 b1 b2 c2 a0 c3 a2-b0 a3-d0 c0-d1"),
    (2, 3, [2, 3], "a1 b1 b2 a0 b3 a2-b0"),
    (2, 4, [5], "a1 a0 a2 a3 a4 a5"),
    (1, 4, [4], "a3 a0 a1 a2 a4"),
    (0, 1, [2, 0, 0], "a0 a1-b0 a2-c0"),
    (2, 1, [2], "a0 a1 a2"),
    (2, 2, [3, 1], "a1 b0 a2 a3 a0-b1"),
    (1, 4, [1, 4], "b1 b2 b3 a0 b4 a1-b0"),
    (0, 3, [0, 2, 0], "b0 a0 b2 b1-c0"),
    (1, 2, [2, 1, 1], "b0 a1 a2 a0-c1 b1-c0"),
    (5, 1, [5], "a1 a2 a3 a4 a5 a0"),
    (0, 3, [2], "a1 a2 a0"),
    (3, 3, [1, 5], "b1 b2 b3 a0 b4 b5 a1-b0"),
]


def encode(port):
    """Match Plan::compile. Output blocks start after the boundary."""
    return (OUTPUTS.index(port[0]) + 2) * 16 + int(port[1:])


def layout(left, right, outputs, text):
    peers = text.split()
    boundary = peers[:left + right]
    internal = [tuple(w.split("-")) for w in peers[left + right:]]
    ports = [f"{name}{k}" for name, arity in zip(OUTPUTS, outputs) for k in range(arity + 1)]
    endpoints = [p for p in boundary if not p.startswith("@")]
    endpoints.extend(p for wire in internal for p in wire)
    if (len(outputs) > len(OUTPUTS) or len(boundary) != left + right
            or sorted(ports) != sorted(endpoints)
            or any(len(w) != 2 or all(p[1:] == "0" for p in w) for w in internal)):
        raise ValueError(f"Bad wiring: {text}")
    # Input positions are smaller than all encoded output ports.
    wires = []
    for i, peer in enumerate(boundary):
        if peer.startswith("@"):
            j = int(peer[1:])
            if not (0 <= j < len(boundary)) or i == j or boundary[j] != f"@{i}":
                raise ValueError(f"Unmatched boundary splice: {text}")
            if i < j:
                wires.append((i, j))
        else:
            wires.append((i, encode(peer)))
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
                     if p.startswith("@") or (plan[p[0]], int(p[1:])) != slots[i]}
            yield (len(reused), -len(moved)), plan, moved

    _, plan, moved = max(assignments(), key=lambda entry: entry[0])
    return slots, plan, moved


def alias_tests(slots, moved, left, right, *, tagged):
    # A moved slot can be wired back to another moved slot. Rewriting
    # either can then invalidate the saved peer of the other. In the
    # tagged engine a slot left in place remains a valid peer. Compare
    # each pair of moved slots just once, using a conservative range
    # check when three or more direct comparisons would be needed.
    for index, i in enumerate(moved):
        later = list(moved)[index + 1:]
        if not tagged or len(later) > 2:
            yield f"pair.contains(x{i}, {left}, {right})"
        else:
            for j in later:
                side, k = slots[j]
                yield f"x{i} == pair.{side} + {k}"


def body(left, right, outputs, boundary, internal, *, tagged):
    """Emit the same wiring for two encodings of principal endpoints."""
    def symbol(i):
        # The first labels fit into the plan. Longer replacements need the
        # rule index, stored in the upper 16 bits of a tagged descriptor.
        if i < PACKED_SYMBOLS:
            return f"plan.symbol({i})"
        rule = "(pair.rule >> 48)" if tagged else "pair.rule"
        return f"rules.table[{rule} as usize].agents[{i}].0"

    def endpoint(port):
        name, k = port[0], int(port[1:])
        if k:
            return f"{name} + {k}"
        if tagged:
            return f"principal({name}, {symbol(OUTPUTS.index(name))})"
        return f"PRINCIPAL | {name}"

    slots, plan, moved = reuse((left, right), outputs, boundary)
    # Check for interfering writes before changing any slot.
    for i in moved:
        side, k = slots[i]
        yield f"let x{i} = self.words[(pair.{side} + {k}) as usize];"
    tests = list(alias_tests(slots, moved, left, right, tagged=tagged))
    if tests:
        yield "if " + "\n    || ".join(tests) + " {"
        yield "    self.contract(rules, pair)?;"
        yield "    return Ok(None);"
        yield "}"

    for i, (name, source) in enumerate(plan.items()):
        if source:
            yield f"let {name} = pair.{source};"
            if not tagged:
                yield f"self.words[{name} as usize] = {symbol(i)};"
        else:
            yield f"let {name} = self.fast_allocate::<{outputs[i]}>({symbol(i)})?;"
    for side, size in [("left", left), ("right", right)]:
        if side not in plan.values():
            yield f"self.retire(pair.{side}, {size});"

    for a, b in internal:
        if a[1:] == "0":
            a, b = b, a
        yield f"self.link_aux({endpoint(a)}, {endpoint(b)});"

    # Exactly one external principal connection can yield a direct
    # successor. More than one goes through the normal active-pair queue.
    possible = []
    splices = []
    for i, peer in moved.items():
        if peer.startswith("@"):
            j = int(peer[1:])
            if i < j:
                splices.append((i, j))
        elif peer[1:] == "0":
            possible.append((i, peer[0]))
        else:
            yield f"self.link_aux({endpoint(peer)}, x{i});"
    for i, j in splices:
        yield f"self.connect(rules, x{i}, x{j})?;"
    if not splices and len(possible) == 1:
        i, name = possible[0]
        j = OUTPUTS.index(name)
        yield f"self.successor(rules, single, x{i}, {name}, {symbol(j)})"
    else:
        for i, name in possible:
            yield f"self.connect(rules, x{i}, {endpoint(name + '0')})?;"
        yield "Ok(None)"


def render(*, tagged):
    matches = {}
    cases = []
    repeated = []
    patterns = TAGGED_PATTERNS if tagged else PATTERNS
    for i, (a, b, arities, text) in enumerate(patterns, 1):
        boundary, internal, signature = layout(a, b, arities, text)
        key = f"({a}, {b}, &{arities}, &{signature})"
        if key in matches or i >= 256:
            raise ValueError(f"Duplicate or excessive pattern: {key}")
        matches[key] = f"        {key} => {i},"
        lines = body(a, b, arities, boundary, internal, tagged=tagged)
        if tagged and i <= REPEATED:
            # The closure confines early returns to this one contraction.
            repeated.extend([
                f"            {i} => loop {{",
                "                let plan = super::Plan(pair.rule);",
                "                let next = (|| -> Result<Option<Pair>> {",
            ])
            for line in lines:
                repeated.extend("                    " + part for part in line.splitlines())
            repeated.extend([
                "                })()?;",
                "                let Some(next) = self.advance(single, steps, next)? else {",
                "                    return Ok(None);",
                "                };",
                f"                if next.rule as u8 != {i} {{",
                "                    return Ok(Some(next));",
                "                }",
                "                pair = next;",
                "            },",
            ])
        else:
            cases.append(f"            {i} => {{")
            for line in lines:
                cases.extend("                " + part for part in line.splitlines())
            cases.append("            }")
    principal = "principal" if tagged else "PRINCIPAL"
    plan = "super::Plan(pair.rule)" if tagged else "rules.plans[pair.rule as usize]"
    entry = """
    #[rustfmt::skip]
    #[inline(always)]
    pub(super) fn apply(&mut self, rules: &Rules, pair: Pair, single: bool) -> Result<Option<Pair>> {"""
    if tagged:
        entry = """
    #[rustfmt::skip]
    #[inline(always)]
    pub(super) fn run_same(
        &mut self, rules: &Rules, mut pair: Pair, single: bool, steps: &mut usize,
    ) -> Result<Option<Pair>> {
        match pair.rule as u8 {
""" + "\n".join(repeated) + """
            _ => {
                let next = self.other(rules, pair, single)?;
                self.advance(single, steps, next)
            }
        }
    }

    #[rustfmt::skip]
    #[inline(never)]
    fn other(&mut self, rules: &Rules, pair: Pair, single: bool) -> Result<Option<Pair>> {"""
    return f"""// Generated by runtime/generate_dispatch.py. Do not edit by hand.
use super::{{Net, Pair, Rules, {principal}}};
use anyhow::Result;

pub(super) const MAX_OUTPUTS: usize = {len(OUTPUTS)};
pub(super) const PACKED_SYMBOLS: usize = {PACKED_SYMBOLS};
""" + """
#[rustfmt::skip]
pub(super) fn identify(a: usize, b: usize, arities: &[u8], wires: &[u16]) -> u8 {
    match (a, b, arities, wires) {
""" + "\n".join(matches.values()) + """
        _ => 0,
    }
}

impl Net {""" + entry + """
        let plan = """ + plan + """;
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
    parser.add_argument("--check", action="store_true", help="fail if either dispatcher is stale")
    args = parser.parse_args()
    for module in ("small", "tagged"):
        dest = Path(__file__).parent / "src" / module / "dispatch.rs"
        code = render(tagged=module == "tagged")
        if args.check:
            if not dest.is_file() or dest.read_text() != code:
                raise SystemExit(f"Run python3 runtime/generate_dispatch.py to update {dest}")
        else:
            dest.parent.mkdir(exist_ok=True)
            dest.write_text(code)
    print(f"Specialized wiring patterns: {len(PATTERNS)} standard, {len(TAGGED_PATTERNS)} tagged")
