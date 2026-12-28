"""Direct finite evaluations of the revised formulas on small templates."""
from itertools import product
from random import Random
import syntax as z


class Simplex:
    """Bit number t means truth at the nonempty team with vertex mask t."""
    def __init__(self, n):
        self.n = n
        self.root = (1 << n) - 1
        self.all = (1 << (1 << n)) - 2
        self.without = [sum(1 << i for i in range(1, 1 << n) if not (i & (1 << j)))
                        for j in range(n)]

    def imp(self, a, b):
        # Add all superteams of each witness to failure.
        bad = a & ~b
        for j, mask in enumerate(self.without):
            bad |= (bad & mask) << (1 << j)
        return self.all & ~bad

    def holds(self, truthset, at):
        return bool(truthset & (1 << at))

    def calculate(self, valuation, *forms):
        val = {z.bot: 0, **valuation}
        for p, value in valuation.items():
            assert self.imp(self.all, value) == value, z.DAG[p]
        for i in sorted(set().union(*(z.subterms(t) for t in forms))):
            term = z.DAG[i]
            if len(term) == 3:
                op, left, right = term
                a, b = val[left], val[right]
                val[i] = a & b if op == '&' else a | b if op == '|' else self.imp(a, b)
            elif term[0] == 'p':
                val.setdefault(i, 0)
            else:
                assert term[0] == 'bot'
        return val

    def upset(self, rng):
        # A random union of principal upsets.
        return sum(1 << t for t in set().union(*[
            {v for v in range(1, self.root + 1) if v & u == v}
            for u in range(1, self.root + 1) if rng.randrange(4) == 0
        ]))


def trial(A, X, w, duplicate=False, share=None):
    """Use the construction on X, then read back from the new model alone.

    Optionally duplicate one marker or let two ordinary leaves share vertices.
    Mark letters remain distinct. Sharing is used only for identical readings.
    """
    mark, Q, star, bar = z.describe(A)
    N = list(mark)
    req = z.cond(z.conj(z.Phi, star), z.Omega)
    test = z.trans(bar[A])
    gold = {t: z.rel(bar[t], z.E) for t in N}
    desc = {t: z.rel(Q[t], z.E) for t in N}
    full = z.rel(star, z.E)
    data = X.calculate(w, test, full, *gold.values(), *desc.values(), z.E, z.Z)
    representative = {t: t for t in N}
    if share is not None:
        t, same = share
        assert z.label(t) == z.label(same) == 'ordinary'
        assert data[gold[t]] == data[gold[same]] and data[desc[t]] == data[desc[same]]
        assert w.get(mark[t], 0) == w.get(mark[same], 0)
        representative[t] = same

    def projected(t):
        return tuple(representative[a] for a in z.triple(t))

    entries = list(product(z.J, [t for t in N if representative[t] == t]))
    if duplicate:
        entries.append((1, A))
    idx = {1 << j: entry for j, entry in enumerate(entries, X.n)}
    M = Simplex(X.n + len(idx))
    colors = {j: sum(b for b, (i, _) in idx.items() if i == j) for j in z.J}
    operations = {projected(t) for t in N if len(z.DAG[t]) == 3}
    v = {}

    def put(p, team, truth=True):
        if truth:
            v[p] = v.get(p, 0) | (1 << team)

    for b in z.special + z.controls:
        v[z.hat[b]] = w.get(b, 0)
    for p in (z.single, z.g, z.ell, z.u):
        v[p] = X.all
    v[z.store], v[z.flag] = data[full], data[test]

    for team in range(X.root + 1, M.root + 1, X.root + 1):
        vertices = [a for b, a in idx.items() if team & b]
        for j, b in enumerate([z.a1, z.a2]):
            put(b, team, all(i & (2 >> j) for i, _ in vertices))
        for j, b in enumerate(z.bits):
            put(b, team, all(z.labels.index(z.label(t)) & (8 >> j) for i, t in vertices))
        for t in N:
            put(mark[t], team, all(representative[t] == s for i, s in vertices))
        put(z.single, team, len(vertices) == 1)
        for p in (z.g, z.ell, z.u):
            put(p, team)
        put(z.flag, team, all((mask & team) != mask for mask in colors.values()))
        triples = list(product(*[[t for i, t in vertices if i == j] for j in z.J]))
        put(z.Eq, team, all(t == a == b for t, a, b in triples))
        put(z.Op, team, all(tr in operations for tr in triples))
        put(z.Out, team, all(tr == projected(A) for tr in triples))

    for b, (_, t) in idx.items():
        for p, reading in [(z.g, gold[t]), (z.ell, desc[t]), (z.u, mark[t])]:
            v[p] |= data.get(reading, 0) << b

    values = M.calculate(v, req, z.Phi, star, z.Omega, z.last)
    assert values[star] == M.all and values[z.Phi] == M.all
    marker_mask = M.root ^ X.root
    expected = M.all ^ ((X.all ^ data[test]) << marker_mask)
    assert values[z.Omega] == values[req] == expected

    # Reconstruct the readings from the marker choices, not from w.
    recovered = {b: v.get(z.hat[b], 0) & X.all for b in z.special + z.controls}
    for t in N:
        samples = [tuple((v[p] >> b) & X.all for p in (z.g, z.ell, z.u))
                   for b, (i, j) in idx.items() if j == representative[t]]
        assert len(samples) >= 3 and len(set(samples)) == 1
        g, ell, u = samples[0]
        recovered[mark[t]] = u
        if z.label(t) == 'ordinary':
            recovered[t] = g
        assert g == data[gold[t]] and ell == data[desc[t]]
    result = X.calculate(recovered, test)
    assert result[test] == data[test]
    return M.root, not X.holds(result[test], X.root)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    # Independent check of the implication evaluator on three vertices.
    d = Simplex(3)
    upsets = [s for s in range(0, d.all + 1, 2) if d.imp(d.all, s) == s]
    assert len(upsets) == 19
    for a, b in product(upsets, repeat=2):
        for t in range(1, d.root + 1):
            direct = all(not d.holds(a, s) or d.holds(b, s)
                         for s in range(1, t + 1) if s & t == s)
            assert d.holds(d.imp(a, b), t) == direct

    p, q = z.atom('demo_p'), z.atom('demo_q')
    c, d, h = z.controls
    X = Simplex(2)
    ordinary = [p, z.g, z.ell, z.u, z.single, z.store, *z.hat.values()]
    templates = [(z.cond(b, z.hole), {b: X.all, z.a2: X.all}) for b in ordinary]
    templates.extend((b, {}) for b in z.special)
    templates.extend([(z.bot, {}), (z.hole, {z.a2: X.all}),
                      (z.conj(z.bot, z.hole), {z.a2: X.all}),
                      (z.disj(z.hole, z.bot), {z.a2: X.all}),
                      (z.conj(p, p), {}), (z.disj(z.hole, z.hole), {z.a2: X.all}),
                      (z.cond(p, z.conj(p, z.hole)), {p: X.all, z.a2: X.all})])
    covered = set()
    count = total = negative = 0
    for A, w in templates:
        size, fails = trial(A, X, {c: 1 << 2, **w})
        if not count:
            assert size == 2047
        assert fails
        covered |= {z.label(n) for n in z.subterms(A)}
        count += 1
        total += size
        negative += fails
    assert covered == set(z.labels)
    for duplicate, share, A, w in [
        (True, None, z.cond(p, z.hole), {p: X.all, z.a2: X.all}),
        (False, (p, q), z.conj(p, q), {}),
        (True, (p, q), z.disj(p, q), {})
    ]:
        size, fails = trial(A, X, {c: 1 << 2, **w}, duplicate, share)
        assert fails
        total += size
        count += 1
        negative += fails
    print('Two data vertices:', count, 'cases,', negative, 'refutations,', total,
          'teams. Repeated leaves, duplicate markers, shared markers and 16 labels checked.')

    rng = Random(20261228)
    X = Simplex(3)
    total = negative = count = 0
    choices = [p, z.hole, z.conj(p, z.hole), z.disj(z.hole, p),
               z.cond(p, z.hole), z.cond(z.g, z.hole), z.cond(z.hat[z.a2], z.hole)]
    for A in choices:
        marks, *_ = z.describe(A)
        for j in range(32):
            letters = list(z.special) + list(ordinary) + list(marks.values())
            w = {b: X.upset(rng) for b in letters}
            w[c] = (1 << 2) if j % 2 == 0 else (1 << 4)
            w[d], w[h] = (0, 0) if j < 16 else (X.upset(rng), X.upset(rng))
            size, fails = trial(A, X, w, duplicate=(j % 4 == 0))
            count += 1
            total += size
            negative += fails
    assert 0 < negative < count
    print('Three data vertices:', count, 'cases,', negative, 'refutations,', total, 'teams.')


if __name__ == '__main__':
    main()
