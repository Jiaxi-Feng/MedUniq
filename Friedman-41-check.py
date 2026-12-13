"""Finite checks for Nonuniqueness for Substitutional Implication.

Run with Python 3.8+ (no third-party packages). The proof is independent of
these tests. All indices below start at zero, and sets are integer bit masks.
The letter assignments used for the finite checks satisfy (a) and (b).
"""
from itertools import product
from random import Random

rng = Random(2137)


def bits(mask):
    """Enumerate members of a set, least first."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def sub(a, b):
    return a & b == a


def union(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def subsets(mask):
    """Enumerate all nonempty subsets of mask."""
    current = mask
    while current:
        yield current
        current = (current - 1) & mask


class Frame:
    def __init__(self, n, stages):
        # Each stage specifies the anchor and maximal earlier downsets.
        # 'all' means use the entire earlier poset as the unique maximum.
        self.n = n
        self.down = [1 << i for i in range(n)]
        self.vertices = (1 << n) - 1
        self.marks = []
        self.family = []
        self.stage = [-1] * n
        self.anchor = []
        self.base = [0] * n
        self.initial = [self.vertices]
        self.ids = {}
        for i, (a, spec) in enumerate(stages):
            self.anchor.append(a)
            blocks = [self.whole()] if spec == 'all' else spec
            assert all(self.ideal(b) for b in blocks)
            family = sorted({
                u for b in blocks for u in subsets(b)
                if u & (1 << a) and bin(u & self.vertices).count('1') >= 2
                and self.ideal(u)
            })
            self.family.append(family)
            for J in family:
                d = len(self.down)
                self.ids[i, J] = d
                self.stage.append(i)
                self.base.append(J)
                variants = union(1 << self.ids[i, L] for L in family if sub(L, J))
                self.down.append(J | variants)
                self.marks.append(d)
            self.initial.append(self.whole())
        self.k = len(stages)

        # Ordinary points come first. R tests implication, P tests admissibility.
        ideals = [u for u in subsets(self.whole()) if self.ideal(u)]
        self.loc = ideals + [self.down[d] for d in self.marks]
        self.extra = [None] * len(ideals) + self.marks
        self.ordinary = {u: i for i, u in enumerate(ideals)}
        self.marked = {d: len(ideals) + i for i, d in enumerate(self.marks)}
        self.R = [
            union(1 << j for j, v in enumerate(self.loc) if sub(v, u))
            for u in self.loc
        ]
        self.P = list(self.R)
        for d in self.marks:
            b, D = self.stage[d], self.base[d]
            endpoint = self.ordinary[1 << self.anchor[b]]
            variants = union(
                1 << self.marked[self.ids[b, L]]
                for L in self.family[b] if sub(L, D)
            )
            self.P[self.marked[d]] = (1 << endpoint) | variants
        self.one = (1 << len(self.loc)) - 1
        self.worlds = range(len(self.loc))
        self.all_values = None
        if len(self.loc) < 13:
            self.all_values = [
                v for v in range(self.one + 1)
                if all(sub(self.P[i], v) for i in bits(v))
            ]

    def whole(self):
        return (1 << len(self.down)) - 1

    def ideal(self, u):
        return all(sub(self.down[i], u) for i in bits(u))

    def random_value(self):
        return union(self.P[i] for i in self.worlds if rng.random() < 0.13)

    def implies(self, p, q):
        bad = p & ~q
        return union(1 << i for i in self.worlds if not self.R[i] & bad)


def check(K, P, qs, ts, r, marked_root, full=False):
    """Evaluate the formulas in P and reconstruct h from their truth sets."""
    implies = P.implies
    one = P.one

    def conj(values):
        return one ^ union(one ^ v for v in values)

    gamma = one if marked_root else implies(r, 0)
    eta = [
        q & gamma & conj(implies(v, 0) for v in qs[i+1:])
        for i, q in enumerate(qs)
    ]
    endpoints = [P.ordinary[1 << j] for j in range(P.n)]
    colors = []
    for e in endpoints:
        stages = [i for i, val in enumerate(eta) if val & (1 << e)]
        assert len(stages) <= 1
        code = sum(((t >> e) & 1) << j for j, t in enumerate(ts))
        colors.append(K.anchor[stages[0]] if stages else code % K.n)

    # Evaluate chi at every point, then check the endpoint characterization.
    no_eta = conj(implies(v, 0) for v in eta)
    delta = [
        conj(t if j & (1 << l) else implies(t, 0) for l, t in enumerate(ts))
        for j in range(1 << len(ts))
    ]
    chi = [
        union(eta[i] for i, a in enumerate(K.anchor) if a == c)
        | (no_eta & union(v for j, v in enumerate(delta) if j % K.n == c))
        for c in range(K.n)
    ]
    mu = [implies(v, 0) for v in chi]
    for c in range(K.n):
        witnesses = union(1 << endpoints[j] for j, a in enumerate(colors) if a == c)
        assert mu[c] == implies(witnesses, 0)

    def only(Y, initial):
        return conj(mu[z] for z in bits(initial & ~Y))

    xi = []
    for i in range(K.k):
        cover = union(only(J, K.initial[i]) for J in K.family[i])
        xi.append(eta[i] & cover)
        for J in K.family[i]:
            mu.append(implies(xi[i], union(mu[t] for t in bits(J))))

    H = [union(1 << i for i, v in enumerate(mu) if not v & (1 << w)) for w in P.worlds]
    h = []
    for w in P.worlds:
        Y = H[w]
        assert K.ideal(Y) and Y
        multiple = bin(Y & K.vertices).count('1') >= 2
        indices = [i for i, v in enumerate(xi) if v & (1 << w)]
        assert len(indices) <= 1
        if P.extra[w] is not None and multiple and indices:
            i = indices[0]
            event = K.ids[i, Y & K.initial[i]]
            assert Y == K.down[event]
            h.append(K.marked[event])
        else:
            h.append(K.ordinary[Y])

    for w in P.worlds:
        assert K.R[h[w]] == union(1 << h[v] for v in bits(P.R[w]))
        assert sub(union(1 << h[v] for v in bits(P.P[w])), K.P[h[w]])
    if full:
        assert H[P.ordinary[P.whole()]] == K.whole()
        assert set(h) == set(K.worlds)

    # Test the predicates lambda_z, including the one-color case.
    predicates = []
    for z in K.worlds:
        val = only(K.loc[z], K.whole())
        if K.extra[z] is not None:
            val &= xi[K.stage[K.extra[z]]]
        predicates.append(val)
        for w in P.worlds:
            if val & (1 << w):
                assert K.P[z] & (1 << h[w])
            if z == h[w]:
                assert val & (1 << w)

    def pull(U):
        return union(1 << w for w, z in enumerate(h) if U & (1 << z))

    values = K.all_values or [K.random_value() for _ in range(10)]
    for U in values:
        theta = union(predicates[z] for z in bits(U))
        assert theta == pull(U)
        if K.all_values is not None:
            for V in values:
                assert implies(theta, pull(V)) == pull(K.implies(U, V))
    return len(h)


def run():
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled.')
    count = points = 0
    source = Frame(2, [(0, 'all')])
    targets = [
        Frame(2, [(0, 'all')]),
        Frame(2, [(0, 'all'), (0, 'all')]),
        Frame(2, [(0, 'all'), (1, [3])]),
    ]
    # All admissible q_i, all colorings from one bit at the endpoints,
    # and either gamma = top or gamma = neg r with every admissible r.
    for K in targets:
        for qs in product(source.all_values, repeat=K.k):
            for mask in range(4):
                ts = [union(1 << source.ordinary[1 << i] for i in bits(mask))]
                for r in [None] + source.all_values:
                    points += check(K, source, qs, ts, r, r is None)
                    count += 1
    print('Exhaustive parameter checks:', count, 'source points:', points, flush=True)

    targets.extend([
        Frame(3, [(0, 'all'), (1, [7])]),
        Frame(3, [(0, [3, 5]), (2, 'all')]),
        Frame(2, [(0, 'all'), (0, 'all'), (1, 'all')]),
    ])
    for _ in range(2200):
        K, P = rng.choice(targets), rng.choice(targets)
        qs = [P.random_value() for _ in range(K.k)]
        ts = [P.random_value(), P.random_value()]
        points += check(K, P, qs, ts, P.random_value(), rng.choice([False, True]))
        count += 1
    print('Including randomized checks:', count, 'source points:', points, flush=True)

    for a in [0, 1]:
        K = Frame(2, [(0, 'all'), (a, 'all')])
        P = Frame(3, [(0, [3]), (2, 'all')])
        qs = []
        for i in range(2):
            endpoint = P.ordinary[1 << P.anchor[i]]
            marks = union(1 << P.marked[d] for d in P.marks if P.stage[d] == i)
            qs.append((1 << endpoint) | marks)
        for mode in [False, True]:
            check(K, P, qs, [1 << P.ordinary[2]], 0, mode, full=True)
    print('Surjectivity checks passed for repeated and distinct anchors in both modes.')


if __name__ == '__main__':
    run()
