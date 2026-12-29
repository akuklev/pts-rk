"""Deterministic searches for compatible groups of symbols.

The search proposes an assignment of symbols. The build independently checks
every rule after applying that assignment, including collisions.
"""

from collections import Counter, defaultdict


# Indices in the trimmed union. The final unary specializations need small
# partner sets for the copy and return controls, so keep these classes intact
# during the last two passes.
COPY_AND_RETURN = (1101, 1625, 5333, 5335, 5978, 5982, 6435, 6437, 6535, 6537, 5298, 5300)


def _index(table):
    reader = table["input"]
    public = set(reader["controller"]["agents"] + reader["digits"] + [reader["end"]])
    for graph in table["output"].values():
        public.update(graph["agents"])

    labels = [
        (tag["positive"], tag["arity"], i in public)
        for i, tag in enumerate(table["symbols"])
    ]
    rows = [{} for _ in labels]
    shapes = {}
    for rule in table["rules"]:
        # For a fixed shape only the identities of the new agents can differ.
        wires = tuple(sorted(tuple(sorted(map(tuple, edge))) for edge in rule["wires"]))
        agents = tuple(rule["agents"])
        signature = wires, tuple(labels[i][1] for i in agents)
        shape = shapes.setdefault(signature, len(shapes))
        left, right = rule["pair"]
        rows[left][right] = rows[right][left] = (shape, agents)
    return labels, rows


def _seeds(labels, rows, origins, boundary):
    """Match roles in local rules, first by port type and then by neighborhood."""
    def profiles(colors=None):
        counts = [Counter() for _ in labels]
        for x, row in enumerate(rows):
            if not labels[x][0]:
                continue
            for y, (shape, agents) in row.items():
                ids = (x, y, *agents)
                types = tuple(labels[i][:2] for i in ids)
                if colors is not None:
                    context = tuple(colors[i] for i in ids)
                for pos, i in enumerate(ids):
                    counts[i][pos, shape, types] += 1
                    if colors is not None:
                        counts[i][pos, shape, context] += 1
        return counts

    classes = {}
    colors = []
    for label, profile in zip(labels, profiles()):
        key = label, tuple(sorted(profile.items()))
        colors.append(classes.setdefault(key, len(classes)))
    counts = profiles(colors)

    # Look up compact-side symbols sharing each feature. Rare matches carry
    # more weight. Very common features contribute little and cost most.
    index = defaultdict(list)
    for i, profile in enumerate(counts):
        if origins[i] < boundary:
            for feature, count in profile.items():
                index[feature].append((i, count))
    candidates = []
    for j, profile in enumerate(counts):
        if origins[j] < boundary:
            continue
        scores = Counter()
        for feature, count in profile.items():
            hits = index.get(feature, ())
            if len(hits) < 45:
                for i, other in hits:
                    scores[i] += min(count, other) / len(hits) ** 0.6
        candidates.extend((score, i, j) for i, score in scores.most_common(5))

    # Select disjoint seed pairs before changing any rows.
    chosen = set()
    pairs = []
    for score, i, j in sorted(candidates, reverse=True):
        if round(score, 3) < 3.2:
            break
        if i not in chosen and j not in chosen:
            chosen.update((i, j))
            pairs.append((i, j))
    return pairs


class _Partition:
    def __init__(self, labels, rows):
        self.labels = labels
        self.rows = rows
        self.parent = list(range(len(labels)))
        self.frozen = set()

    def find(self, i):
        # No path compression. A speculative merge must be reversible.
        while self.parent[i] != i:
            i = self.parent[i]
        return i

    def merge(self, i, j, *, commit, cap=265):
        """Close a proposed merge under all collisions, undoing failed trials.

        The score counts eliminated rules first and then merged symbols.
        A row remains available under its old name to undo each changed edge.
        """
        rows = self.rows
        todo = [(i, j)]
        undo = []
        saved = 0
        score = (-1, -1)
        while todo:
            x, y = todo.pop()
            x, y = self.find(x), self.find(y)
            if x == y:
                continue
            positive, _, public = self.labels[x]
            if public or self.labels[x] != self.labels[y] or x in self.frozen or y in self.frozen:
                break
            if len(rows[x]) > len(rows[y]):
                x, y = y, x
            # Limit new partners of positive symbols after seeding. A row
            # already above the cap may still absorb a subset of its partners.
            if positive and len(rows[x]) + len(rows[y]) > cap:
                if len(rows[x].keys() - rows[y].keys()) > max(0, cap - len(rows[y])):
                    break
            self.parent[x] = y
            changes = []
            undo.append((x, y, changes))
            for z, rule in rows[x].items():
                other = rows[y].get(z)
                if other is None:
                    rows[y][z] = rows[z][y] = rule
                else:
                    if rule[0] != other[0]:
                        break
                    todo.extend(zip(rule[1], other[1]))
                    saved += 1
                del rows[z][x]
                changes.append((z, other is None))
            else:
                continue
            break
        else:
            score = saved, len(undo)
            if commit:
                return score

        for x, y, changes in reversed(undo):
            self.parent[x] = x
            for z, added in changes:
                rows[z][x] = rows[x][z]
                if added:
                    del rows[y][z]
                    del rows[z][y]
        return score

    def sweep(self, positive, threshold):
        """Try larger rows first. Break ties by the order of previous choices."""
        order = [
            i for i, (sign, _, public) in enumerate(self.labels)
            if sign == positive and not public and self.parent[i] == i
        ]
        order.sort(key=lambda i: -len(self.rows[i]))
        pools = defaultdict(list)
        for i in order:
            if self.parent[i] != i:
                continue
            pool = pools[self.labels[i]]
            if threshold:
                best = (-1, -1)
                for j in pool:
                    if self.parent[j] != j or self.rows[i].keys().isdisjoint(self.rows[j]):
                        continue
                    score = self.merge(i, j, commit=False)
                    if score > best:
                        best, partner = score, j
                if best[0] >= threshold:
                    self.merge(i, partner, commit=True)
            else:
                for j in pool:
                    if self.parent[j] == j and self.merge(i, j, commit=True)[0] >= 0:
                        break
            if self.parent[i] == i:
                pool.append(i)


def search(table, origins, boundary):
    """Return one dense target identifier for each symbol in the trimmed union.

    origins[i] is the symbol before trimming. Values below boundary come from
    the compact machine. All other symbols belong to the tree or to dispatch.
    """
    labels, rows = _index(table)
    groups = _Partition(labels, rows)
    for i, j in _seeds(labels, rows, origins, boundary):
        groups.merge(i, j, commit=True, cap=len(labels))
    for threshold, first_sign in [(3, False), (1, True), (0, False)]:
        if threshold == 0:
            groups.frozen = {groups.find(i) for i in COPY_AND_RETURN}
        groups.sweep(first_sign, threshold)
        groups.sweep(not first_sign, threshold)
    return dense_classes(groups)


def regroup(table):
    """Reuse labels freed by pruning or specialized for disjoint partner sets."""
    groups = _Partition(*_index(table))
    for threshold in (2, 1, 0, 0):
        groups.sweep(True, threshold)
        groups.sweep(False, threshold)
    return dense_classes(groups)


def dense_classes(groups):
    roots = [groups.find(i) for i in range(len(groups.labels))]
    dense = {root: i for i, root in enumerate(sorted(set(roots)))}
    return [dense[root] for root in roots]
