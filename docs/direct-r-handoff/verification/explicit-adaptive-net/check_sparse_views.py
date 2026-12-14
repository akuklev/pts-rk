"""Check the exact view index against explicit contraction and scoped substitution."""

from collections import Counter
import json
import random

from sparse_views import MARK, APP, LAM, PROD, ContractedViews, Rope, name_ropes


def sort(i):
    return 8*i+2


def symbol(i):
    return 8*i+3


def index(i):
    return 8*i+4


def is_index(t):
    return isinstance(t, int) and t % 8 == 4


def flatten(t):
    if isinstance(t, int):
        return [t]
    return [t[0]] + flatten(t[1]) + flatten(t[2])


def project(t, depth=0):
    if is_index(t):
        k = t//8
        return MARK if k == depth else index(k-(k > depth))
    if isinstance(t, int):
        return t
    op, a, b = t
    return op, project(a, depth), project(b, depth+(op != APP))


def closed(t, depth=0):
    if isinstance(t, int):
        return not is_index(t) or t//8 < depth
    op, a, b = t
    return closed(a, depth) and closed(b, depth+(op != APP))


def lift(t, by, depth=0):
    if is_index(t):
        return index(t//8 + (by if t//8 >= depth else 0))
    if isinstance(t, int):
        return t
    op, a, b = t
    return op, lift(a, by, depth), lift(b, by, depth+(op != APP))


def substitute(t, v, depth=0):
    if is_index(t):
        k = t//8
        return lift(v, depth) if k == depth else index(k-(k > depth))
    if isinstance(t, int):
        return t
    op, a, b = t
    return op, substitute(a, v, depth), substitute(b, v, depth+(op != APP))


def contract(t, v):
    if t == v:
        return MARK
    if isinstance(t, int):
        return t
    return t[0], contract(t[1], v), contract(t[2], v)


def treenodes(t):
    yield t
    if not isinstance(t, int):
        yield from treenodes(t[1])
        yield from treenodes(t[2])


def balanced(items):
    if len(items) == 1:
        return items[0]
    k = len(items)//2
    return APP, balanced(items[:k]), balanced(items[k:])


def generate(rng, depth, fuel):
    if fuel == 0 or rng.randrange(3) == 0:
        atoms = [sort(rng.randrange(3)), symbol(rng.randrange(3))]
        if depth:
            atoms.append(index(rng.randrange(depth)))
        return rng.choice(atoms)
    op = rng.choice([APP, LAM, PROD])
    return op, generate(rng, depth, fuel-1), generate(rng, depth+(op != APP), fuel-1)


def bank_spans(args):
    bank, spans = [], []
    for arg in args:
        raw = flatten(arg)
        spans.append((len(bank), len(raw)))
        bank.extend(raw)
    return bank, spans


class Batch:
    def __init__(self, bodies, targets, args):
        self.bodies, self.targets, self.args = bodies, targets, args
        self.projected = [project(x) for x in bodies]
        self.occurs = [MARK in flatten(x) for x in self.projected]
        self.target_closed = [closed(x) for x in targets]
        self.arg_closed = [closed(x) for x in args]
        bank, spans = bank_spans(args)
        self.tree_count = len(bodies)
        self.cache = ContractedViews([flatten(x) for x in self.projected + targets], bank)
        self.keys = [self.cache.argument_key(*s) for s in spans]

    def verdict(self, i, j, k):
        if not self.target_closed[j]:
            return False
        t = self.tree_count+j
        if not self.occurs[i]:
            return self.cache.identity_name(i) == self.cache.identity_name(t)
        if not self.arg_closed[k]:
            return False
        key = self.keys[k]
        return self.cache.name(i, key) == self.cache.name(t, key)


def all_queries(batch, counts):
    for i, body in enumerate(batch.bodies):
        for k, arg in enumerate(batch.args):
            ordinary = substitute(body, arg)
            for j, target in enumerate(batch.targets):
                expected = closed(target) and ordinary == target
                assert batch.verdict(i, j, k) == expected, (body, target, arg)
                counts['queries'] += 1
                counts['accept'] += expected
                counts['open_arg'] += not batch.arg_closed[k]
                counts['no_hole_with_open_arg_accepts'] += expected and not batch.occurs[i] and not batch.arg_closed[k]
                counts['hole_with_open_arg_rejects'] += not expected and batch.occurs[i] and not batch.arg_closed[k]


def all_view_names():
    v, a, b = (LAM, sort(0), index(0)), sort(0), symbol(0)
    operands = [MARK, a, b, (APP, MARK, MARK), (APP, v, v), (APP, a, a),
                (APP, (APP, v, v), (APP, a, MARK)), (PROD, a, (LAM, a, index(1)))]
    for length in (4, 5, 6, 8, 9, 15, 16, 17, 33):
        operands.extend([balanced([v, MARK, a, b, v] * (length//5)+[v]*(length%5)),
                         balanced([v]*length)])
    args = sorted({x for t in operands for x in treenodes(t) if MARK not in flatten(x)},
                  key=lambda x: tuple(flatten(x)))
    args.append(symbol(567))
    bank, spans = bank_spans(args)
    obj = ContractedViews([flatten(t) for t in operands], bank)
    keys = [obj.argument_key(*span) for span in spans]
    names, words, checked = {}, {}, 0
    # Give every materialized answer an independent one-piece representative in
    # the same exact-name batch. No materialized answer enters the implementation.
    literals = [cell for term in operands for cell in flatten(term)] + [MARK]
    reference, reference_queries = [], []
    found = set()
    for s, term in enumerate(operands):
        for j, value in enumerate(args):
            flat = tuple(flatten(contract(term, value)))
            ident = obj.name(s, keys[j])
            assert ident[0] == len(flat)
            assert names.setdefault(flat, ident) == ident
            assert words.setdefault(ident, flat) == flat
            found.add(obj.view_id(s, keys[j]))
            reference_queries.append(obj.view_id(s, keys[j]))
            reference.append(Rope([(len(literals), len(flat))], obj.width))
            literals.extend(flat)
            checked += 1
        assert obj.view_id(s, keys[-1]) == obj.identity[s]
    assert len(found) == len(obj.ropes)
    roots, _ = name_ropes(literals, obj.ropes+reference, obj.width)
    assert all(roots[computed] == roots[len(obj.ropes)+j]
               for j, computed in enumerate(reference_queries))
    assert ContractedViews([], []).results == []
    singleton = ContractedViews([[MARK]], [])
    assert singleton.results == [(1, MARK)]
    return dict(queries=checked, materialized_equalities=len(reference),
                different_outputs=len(names), **obj.stats)


def overlapping_argument_bank():
    v = LAM, symbol(1), index(0)
    ordinary = [sort(0), v, (APP, v, v), symbol(9)]
    source = balanced(ordinary*5)
    bank = flatten(source)
    arguments = list(treenodes(source))
    # Raw offsets overlap: the root argument contains every other interval, and
    # identical copies have different starting addresses.
    spans = [(p, len(flatten(t))) for p, t in enumerate(arguments)]
    catalog = [project((LAM, sort(0), index(1))), (APP, v, v), (APP, MARK, v),
               balanced([v]*8), balanced([MARK]*8), (LAM, sort(0), index(0))]
    obj = ContractedViews([flatten(t) for t in catalog], bank)
    output_words, output_ids, value_ids, value_words = {}, {}, {}, {}
    c = 0
    for arg, span in zip(arguments, spans):
        key = obj.argument_key(*span)
        assert value_ids.setdefault(arg, key) == key and value_words.setdefault(key, arg) == arg
        for i, t in enumerate(catalog):
            ans = obj.name(i, key)
            expected = tuple(flatten(contract(t, arg)))
            assert output_words.setdefault(ans, expected) == expected
            assert output_ids.setdefault(expected, ans) == ans and len(expected) == ans[0]
            c += 1
    return dict(resident_tokens=len(bank), intervals=len(spans), distinct_arguments=len(value_ids),
                queries=c, conceptual_copy_tokens=sum(l for _, l in spans))


def independent_semantics():
    rng, counts = random.Random(901381), Counter()
    for _ in range(18):
        v = (LAM, symbol(1), index(0))
        bodies = [index(0), (LAM, index(0), index(0)), (LAM, sort(0), index(1)),
                  (PROD, index(0), (APP, index(1), index(0))), sort(0),
                  index(1), (PROD, symbol(2), (LAM, index(1), index(2)))]
        bodies += [balanced([index(0)]*12+[v]*n+[sort(1)]) for n in (0, 1, 2, 9)]
        bodies += [generate(rng, 3, 5) for _ in range(10)]
        args = [v, sort(0), symbol(1), index(0), (LAM, index(0), index(0)),
                generate(rng, 0, 3), generate(rng, 3, 3)]
        targets = [substitute(b, v) for b in bodies] + [substitute(b, args[1]) for b in bodies]
        targets += [generate(rng, 0, 3) for _ in range(5)] + [index(0)]
        all_queries(Batch(bodies, targets, args), counts)
    assert counts['no_hole_with_open_arg_accepts'] and counts['hole_with_open_arg_rejects']
    return dict(counts)


def stress():
    value = LAM, sort(0), index(0)
    terms = [balanced([value if i%7 else symbol(0) for i in range(1537)]),
             balanced([MARK if i%5 else value for i in range(1703)]),
             balanced([symbol(i) for i in range(1001)]),
             balanced([sort(0)]*1025)]
    args = [value, sort(0), symbol(0), symbol(7777), balanced([sort(0)]*8)]
    bank, spans = bank_spans(args)
    obj = ContractedViews([flatten(t) for t in terms], bank)
    observed, unique = {}, {}
    for i, t in enumerate(terms):
        for j, v in enumerate(args):
            id_ = obj.name(i, obj.argument_key(*spans[j]))
            target = tuple(flatten(contract(t, v)))
            assert observed.setdefault(id_, target) == target
            assert unique.setdefault(target, id_) == id_
            assert len(target) == id_[0]
    return dict(queries=len(terms)*len(args), **obj.stats)


def repeated_hole_cases():
    # The same argument can occur both literally and at substituted positions.
    rng = random.Random(938734)
    hole, s, g0 = index(0), sort(0), symbol(0)
    value = (LAM, symbol(1), index(0))
    other = (LAM, symbol(2), index(0))
    counts = Counter()
    for _ in range(32):
        args = [s, g0, value, hole, index(1), generate(rng, 0, 2), generate(rng, 2, 2)]
        bodies = [hole, s, index(1), (PROD, s, index(1)), (PROD, hole, index(0))]
        bodies.extend(generate(rng, 3, 3) for _ in range(6))
        for copies in (0, 1, 2, 12):
            bodies.append(balanced([hole] * 16 + [value] * copies + [g0]))
        bodies.extend([balanced([value] * 12 + [hole]),
                       (LAM, (APP, g0, hole), (PROD, index(1), (APP, index(0), index(2))))])
        targets = [substitute(b, value) for b in bodies]
        targets.extend(substitute(b, s) for b in bodies)
        targets.extend([(LAM, g0, index(0)), index(1), generate(rng, 0, 4),
                        balanced([value] + [other] * 15 + [g0]),
                        balanced([value] * 16 + [symbol(2)]), balanced([other] * 13)])
        all_queries(Batch(bodies, targets, args), counts)
    return dict(counts)


if __name__ == '__main__':
    result = dict(all_views=all_view_names(), substitution=independent_semantics(),
                  repeated_holes=repeated_hole_cases(),
                  overlapping_arguments=overlapping_argument_bank(), stress=stress())
    print(json.dumps(result, indent=2, sort_keys=True))
