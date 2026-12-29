"""Small open-graph checks for the adaptive reader and radix workspace."""

from check_prefix import graph
from replay import canonical, step


def check_width(tags, rules, original, copies):
    arity = [tag["arity"] for tag in tags]
    digits = (96, 95)
    end = (97,)

    def reduce(state, table, stop=None):
        for _ in range(1024):
            nodes, edges = state
            for (i, p), (j, q) in edges:
                if min(i, j) < 0 or p or q:
                    continue
                if not tags[nodes[i]]["positive"]:
                    i, j = j, i
                if nodes[j] == stop:
                    continue
                state = step(state, i, j, table[nodes[i], nodes[j]], arity)
                break
            else:
                return canonical(state, arity)
        raise ValueError("width check exceeded its step limit")

    def unary(value, length, zero, last):
        result = (last,)
        for i in reversed(range(length)):
            result = (zero - ((value >> i) & 1), result)
        return result

    def reader(e, words):
        # The reader holds the external stream in reverse order. Stop
        # at the first dispatch control with the unused bank gone.
        bits = end
        for word in words:
            for i in range(2 * e):
                bits = (digits[(word >> i) & 1], bits)
        state = graph(end, (676, bits, unary(0, 2 * e, 96, 97), 0))
        width = 2 * e if any(w >> e for w in words) else e + (e % 2 == 0)
        bank = end
        for word in reversed(words):
            bank = (19, unary(word, width, 96, 97), bank)
        assert reduce(state, rules, 407) == canonical(graph(bank, (407, 0)), arity)

    def gauge(width):
        # Three initial bits are restored verbatim. Each subsequent bit
        # contributes one raw blank. Workspace ticks depend on parity.
        ticks = width if width % 2 else width // 2
        word = unary(0x5A5, 3 + width, 96, 97)
        raw = unary(0, width, 58, 59)
        fields = unary(0, 6 + 2 * ticks, 63, 64)
        scratch = unary(0, width + 4 * ticks, 63, 64)
        goal = graph((60, word, raw, fields, scratch), 0)
        assert reduce(graph(word, (412, 0)), rules) == canonical(goal, arity)

    for e in range(1, 7):
        low, high = (1 << e) - 1, 1 << e
        for words in ([], [0], [low, 1, 0], [high, 0], [1, high], [0, high | low, 1]):
            reader(e, words)
    for width in range(1, 13):
        gauge(width)
    print("Checked 36 grouped-word cases and 12 workspace widths on open graphs")

    for control, zero in copies:
        for value, length in [(0, 0), (0, 1), (1, 1), (0x4D, 7), (0xB62D, 16)]:
            word = unary(value, length, zero, zero + 1)
            state = graph(word, (control, 0))
            assert reduce(state, rules) == reduce(state, original)
    print(f"Checked {len(copies)} word traversals on five input words each")
