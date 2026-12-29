"""One-ended paired reader. Counters and padding are ordinary interaction rules."""

from combine import emitter

# IDs at the interface of the grouped machine, before final classification.
ZERO, ONE, END, CELL = 96, 95, 97, 19
DISCARD, SWITCH = 555, 407
NIL = (END,)
DIGITS = (ZERO, ONE)
COUNT_BLOCK = 7
GROUP_BLOCK = 3


def zeros(n, tail=NIL):
    for _ in range(n):
        tail = (ZERO, tail)
    return tail


class Reader:
    def __init__(self, table):
        reader = table["input"]
        assert reader["digits"] == list(DIGITS) and reader["end"] == END
        assert reader["controller"]["agents"][-2:] == [559, 560]
        self.tags = table["symbols"].copy()
        self.rules = {tuple(r["pair"]): r for r in table["rules"]}
        self.emit = emitter(self.tags, self.rules)
        # Each unary symbol holds the earlier bit followed by the later one.
        self.pairs = {(i, j): self.label(1, True) for i in DIGITS for j in DIGITS}

    def label(self, arity, positive=False):
        self.tags.append(dict(positive=positive, arity=arity))
        return len(self.tags) - 1

    def count(self):
        """Keep admissible endpoints q * ell, measured in pairs."""
        emit, label = self.emit, self.label
        boundary, remaining, grow = label(5), label(5), label(7)
        marks, read, extra, read_extra = label(6), label(6), label(6), label(6)
        done, self.drop = label(4), label(3)
        controller = dict(
            agents=[boundary, END, END, END, END, 559, 560],
            wires=[[[0, i], [i, 0]] for i in range(1, 5)] + [
                [[0, 5], [5, 0]], [[5, 1], [6, 0]], [[6, 1], [-1, 0]], [[0, 0], [-1, 1]]
            ],
        )

        # At a possible endpoint either stop, or consume one pair before
        # reading the counters. The stored width is therefore ell - 1.
        for first in DIGITS:
            second = label(5)
            emit(first, boundary, 0, (second, 1, 2, 3, 4, 5))
            emit(END, second, 0, (DISCARD, (CELL, 1, (CELL, 2, (CELL, 3, NIL))), 4))
            for last in DIGITS:
                pair = self.pairs[first, last]
                emit(last, second, 3, (remaining, 0, (pair, 1), 2, 4, 5))
        emit(END, boundary, 1, (done, 2, 0, 3, 4))
        emit(ZERO, remaining, 4, (marks, 1, 2, (ZERO, 3), 0, NIL, 5))

        # The countdown expired. Increment the width and consume one
        # extra pair per preceding word before counting the new word.
        chunks = [None] + [label(1, True) for _ in range(COUNT_BLOCK)]
        self.chunks = chunks
        bump = label(4)
        emit(END, remaining, 3, (bump, 0, 1, 2, 4))
        emit(END, bump, 2, (grow, 0, 1, (chunks[1], NIL), zeros(1), NIL, NIL, 3))
        for n in range(1, COUNT_BLOCK + 1):
            top = chunks[n]
            larger = (chunks[n + 1], 0) if n < COUNT_BLOCK else (chunks[1], (top, 0))
            emit(top, bump, 3, (grow, 1, 2, larger, zeros(1), NIL, NIL, 4))
            emit(top, DISCARD, 0, (DISCARD, 1, 2))
        emit(ZERO, grow, 0, (grow, 1, 2, 3, (ZERO, 4), (ZERO, 5), (ZERO, 6), 7))
        emit(END, grow, 5, (extra, 0, 1, 2, (ZERO, 4), 3, 6))
        emit(ZERO, extra, 1, (read_extra, 0, 2, 3, 4, 5, 6))
        emit(END, extra, 2, (marks, 0, 1, 3, 4, NIL, 5))
        emit(END, marks, 0, (boundary, 1, 2, 3, 4, 5))

        def next_pair(state, continuation, *, last):
            # A premature end leaves the saved pairs and all counters
            # to discard. The last pair resumes at the next counter mark.
            reject = (DISCARD, (CELL, 1, (CELL, 2, (CELL, 3, (CELL, 4, NIL)))), 5)
            emit(END, state, 0, reject)
            for i in DIGITS:
                second = label(6)
                emit(i, state, 0, (second, 1, 2, 3, 4, 5, 6))
                emit(END, second, 0, reject)
                for j in DIGITS:
                    pair = (self.pairs[i, j], 2)
                    emit(j, second, int(last), (continuation, int(not last), pair, 3, 4, 5, 6))

        steps = [marks, read] + [label(6) for _ in range(COUNT_BLOCK - 1)]
        for n in range(1, COUNT_BLOCK + 1):
            emit(chunks[n], marks, 1, (steps[n], 0, 2, 3, 4, (chunks[n], 5), 6))
            if n > 1:
                next_pair(steps[n], steps[n - 1], last=False)
        next_pair(read, marks, last=True)
        next_pair(read_extra, extra, last=True)
        for pair in self.pairs.values():
            emit(pair, DISCARD, 0, (DISCARD, 1, 2))
        emit(ZERO, done, 0, (done, 1, 2, 3, 4))
        emit(END, done, 0, (self.drop, 1, 2, 3))
        emit(ZERO, self.drop, 0, (self.drop, 1, 2, 3))
        return controller

    def split(self):
        """Recover floor(ell / 2) pair marks and the parity of ell."""
        emit, label = self.emit, self.label
        split = [label(3), label(3)]
        self.parity = [label(0, True), label(0, True)]
        self.scan = [label(5), label(5)]
        self.chain, self.empty = label(2), label(0)
        self.block = label(1, True)
        # Include the single pair consumed by the boundary rule.
        emit(END, self.drop, 1, (split[1], 0, NIL, 2))
        for odd in range(2):
            for n, chunk in enumerate(self.chunks[1:], 1):
                pairs, next_odd = divmod(odd + n, 2)
                blocks, rest = divmod(pairs, GROUP_BLOCK)
                stack = 2
                for _ in range(blocks):
                    stack = (self.block, stack)
                emit(chunk, split[odd], 0, (split[next_odd], 1, zeros(rest, stack), 3))
            emit(END, split[odd], 0, (self.scan[0], 1, (self.parity[odd],), NIL, (self.empty,), 2))

    def words(self):
        """Scan most significant pairs first, then prepend the low bits."""
        emit, label = self.emit, self.label
        parity, chain = self.parity, self.chain
        # Two versions of each state. In full-width mode the high phase
        # also holds the bits saved so far. The bank and queue are shared.
        high = [label(6), label(7)]
        read_high = [label(6), label(7)]
        choose = [label(5), label(6)]
        middle = [label(4), label(5)]
        low = [label(7), label(7)]
        read_low = [label(7), label(7)]
        self.high, self.low = high, low
        for wide in range(2):
            for pair in self.pairs.values():
                saved = [NIL] if wide else []
                emit(pair, self.scan[wide], 1, (high[wide], (pair, 0), NIL, 2, *saved, 3, 4, 5))
            emit(ZERO, high[wide], 1, (read_high[wide], 0, *range(2, 7 + wide)))
            emit(END, high[wide], 2, (choose[wide], 0, 1, *range(3, 6 + wide)))
            emit(parity[1], choose[wide], 0, (middle[wide], 1, *range(2, 5 + wide)))

            # The low phase reverses the counter again. Its final step
            # prepends the entire word to the bank.
            emit(ZERO, low[wide], 1, (read_low[wide], 0, 2, 3, 4, 5, 6, 7))
            for (i, j), pair in self.pairs.items():
                emit(pair, read_low[wide], 1, (low[wide], 0, (ZERO, 2), 3, (i, (j, 4)), 5, 6, 7))
            emit(END, low[wide], 0, (self.scan[wide], 1, 2, (CELL, 3, 4), 5, 6))

        # If the two halves meet on a pair boundary, start the low word
        # with an open tail (wire -1) or its saved full-width suffix.
        emit(parity[0], choose[0], 1, (low[0], 0, NIL, (parity[0],), -1, 2, (chain, -1, 3), 4))
        emit(parity[0], choose[1], 1, (low[1], 0, NIL, (parity[0],), 2, 3, 4, 5))

        # At the first high one, restore the current word's omitted zeros
        # from its spent pair marks, then retry the pair in full mode.
        self.restore = restore = label(8)
        emit(ZERO, restore, 0, (restore, 1, 2, 3, zeros(2, 4), (ZERO, 5), 6, 7, 8))
        emit(END, restore, 1, (high[1], 0, 4, 2, 3, 5, 6, 7))
        for (i, j), pair in self.pairs.items():
            emit(pair, read_high[1], 1, (high[1], 0, (ZERO, 2), 3, (i, (j, 4)), 5, 6, 7))
            if (i, j) == (ZERO, ZERO):
                emit(pair, read_high[0], 1, (high[0], 0, (ZERO, 2), 3, 4, 5, 6))
            else:
                emit(pair, read_high[0], 2, (restore, (pair, 0), (ZERO, 1), 3, NIL, NIL, 4, 5, 6))

            # For odd ell the middle pair straddles the halves. Only
            # its later bit j can force full width.
            emit(pair, middle[1], 1, (low[1], 0, NIL, (parity[1],), (i, (j, 2)), 3, 4, 5))
            if j == ZERO:
                emit(pair, middle[0], 1,
                     (low[0], 0, NIL, (parity[1],), (i, -1), 2, (chain, -1, 3), 4))
            else:
                emit(pair, middle[0], 1, (restore, (pair, 0), NIL, (parity[1],), NIL, NIL, 2, 3, 4))

    def finish(self):
        """Close all outstanding word tails before handing the bank to the switch."""
        emit, label = self.emit, self.label
        short, wide = label(3), label(4)
        self.strip = strip = label(4)
        pad = [label(2, True), label(2, True)]
        emit(END, self.scan[0], 0, (strip, 1, 2, 3, 4))
        emit(ZERO, strip, 0, (strip, 1, 2, 3, 4))
        emit(END, strip, 0, (short, 1, 2, 3))
        for odd in range(2):
            # Narrow words have odd width. Pad an even half by one zero.
            emit(self.parity[odd], short, 1, (pad[odd], 0, 2))
            emit(pad[odd], self.empty, 0, (SWITCH, 1))
            emit(pad[odd], self.chain, 3, (pad[odd], 0, 1), zeros(1 - odd), 2)

        # A late high one requires a complete zero half at every queued
        # tail. Copy the pair marks once per tail, then discard the marks.
        full = [label(3, True), label(3, True)]
        self.fill = fill = [label(6), label(6)]
        self.last = last = label(2)
        emit(END, self.scan[1], 1, (wide, 0, 2, 3, 4))
        for odd in range(2):
            emit(self.parity[odd], wide, 2, (full[odd], 0, 1, 3))
            emit(full[odd], self.chain, 0, (fill[odd], NIL, zeros(odd), 1, 2, 3, 4))
            emit(ZERO, fill[odd], 0, (fill[odd], (ZERO, 1), zeros(2, 2), 3, 4, 5, 6))
            emit(END, fill[odd], 5, (full[odd], 0, 2, 3), 1, 4)
            emit(full[odd], self.empty, 0, (last, 1, 2))
        emit(ZERO, last, 0, (last, 1, 2))
        emit(END, last, 0, (SWITCH, 1))

    def blocks(self):
        """Unroll one group of pair marks without losing the fallback position."""
        emit, block = self.emit, self.block
        for active in self.high + self.low:
            arity = self.tags[active]["arity"]
            states = [self.label(arity) for _ in range(GROUP_BLOCK)]
            emit(block, active, 1, (states[0], 0, *range(2, 1 + arity)))
            for t, state in enumerate(states):
                for (i, j), pair in self.pairs.items():
                    if active == self.high[0]:
                        if (i, j) != (ZERO, ZERO):
                            # Split this block into spent and remaining single marks.
                            emit(pair, state, zeros(t, 2),
                                 (self.restore, (pair, 0), zeros(GROUP_BLOCK - t, 1),
                                  3, NIL, NIL, 4, 5, 6))
                            continue
                        fields = (3, 4, 5, 6)
                    else:
                        fields = (3, (i, (j, 4)), 5, 6, 7)
                    if t + 1 == GROUP_BLOCK:
                        emit(pair, state, 1, (active, 0, (block, 2), *fields))
                    else:
                        emit(pair, state, 0, (states[t + 1], 1, 2, *fields))
        emit(block, self.restore, 0,
             (self.restore, 1, 2, 3, zeros(2 * GROUP_BLOCK, 4), (block, 5), 6, 7, 8))
        emit(block, self.strip, 0, (self.strip, 1, 2, 3, 4))
        emit(block, self.last, 0, (self.last, 1, 2))
        for fill in self.fill:
            emit(block, fill, 0, (fill, (block, 1), zeros(2 * GROUP_BLOCK, 2), 3, 4, 5, 6))


def paired(table):
    reader = Reader(table)
    controller = reader.count()
    reader.split()
    reader.words()
    reader.finish()
    reader.blocks()
    rules = [reader.rules[key] for key in sorted(reader.rules)]
    return dict(table, symbols=reader.tags, input=dict(table["input"], controller=controller),
                rules=rules, rule_count=len(rules))
