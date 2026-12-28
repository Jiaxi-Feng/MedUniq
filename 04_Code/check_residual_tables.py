"""Finite checks for finite-residuals.tex. Run with Python 3.10 or later.

Each team (a nonzero bit mask) is a world. An upset is a bit set
of these worlds. The checks enumerate finite instances of the tables,
not structural completeness or the infinite separation theorem.
"""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def worlds(team):
    out = []
    subteam = team
    while subteam:
        out.append(subteam)
        subteam = (subteam - 1) & team
    return tuple(out)


class Model:
    def __init__(self, ceiling):
        self.root = ceiling
        self.all = (1 << (ceiling + 1)) - 2
        self.down = tuple(
            sum(1 << (team | s) for s in (*worlds(ceiling ^ team), 0))
            for team in range(ceiling + 1)
        )

    def val(self, pred):
        return sum(1 << t for t in range(1, self.root + 1) if pred(t))

    def at(self, value, team=None):
        return bool(value >> (self.root if team is None else team) & 1)

    def imp(self, a, b):
        bad = a & ~b
        blocked = 0
        while bad:
            k = bad & -bad
            bad ^= k
            if not (blocked & k):
                blocked |= self.down[k.bit_length()-1]
        return self.all & ~blocked

    def neg(self, a):
        return self.imp(a, 0)

    def check(self, a):
        bad = self.all & ~a
        assert all(not self.down[t] & a for t in worlds(self.root) if self.at(bad, t))

    def inner(self, h, w):
        imp = self.imp
        i = self.neg(w)
        e = w | i
        d = imp(i, h)
        E = i | d
        F = imp(w, h) | d
        n = imp(h, e)
        ell = imp(n, e)
        j = imp(ell, e | h)
        def bracket(t):
            return E | imp(d, e | t)
        return E, F, bracket(j | ell), bracket(j), imp(n | ell, E)

    def outer(self, p, c):
        imp = self.imp
        i = self.neg(c)
        e = c | i
        d = imp(i, p)
        n = imp(p, e)
        ell = imp(n, e)
        gamma = self.neg(self.neg(p)) & imp(c, p) & imp(d & ell, p)
        R = e | d
        F = imp(n, R) | imp(ell, R)
        j = imp(ell, e | p)
        W = imp(d & j, e | p | n)
        A1 = imp(n, R) & W
        A2 = imp(n, R) & imp(W, R)
        phi = imp(imp(A1, R) | imp(A2, R), R | n | imp(n, R))
        return gamma, phi, F, d, n, ell


def upsets(ceiling):
    out = [0]
    for t in range(1, ceiling + 1):
        bits = sum(1 << s for s in worlds(t) if s != t)
        out += [x | (1 << t) for x in out if x & bits == bits]
    return out


def inner_outer(n):
    # Y vertices 0,...,n-1, then delta, m1, m2, then right 1,2,3 and c.
    y = (1 << n) - 1
    delta, m1, m2, r1, r2, r3, c = [1 << (n + i) for i in range(7)]
    left = y | delta | m1 | m2
    right = r1 | r2 | r3
    z = Model(left | right)
    out = Model(left | right | c)
    pure_left = z.val(lambda t: not t & right)
    pure_right = z.val(lambda t: not t & left)
    C = 1 << c
    checked = 0
    for u, v in product(upsets(y), repeat=2):
        if u & (1 << y) or v & ~u:
            continue
        if not all(u & (1 << (1 << i)) for i in range(n)):
            continue

        def h_table(t):
            l, r = t & left, t & right
            if not r or not l:
                return t not in (left, right)
            if not l & ~y:
                if r in (r1, r2):
                    return z.at(u, l)
                if r == (r1 | r2):
                    return z.at(v, l)
            return l in (m1, m2) and r in (r1, r2, r3)

        h = z.val(h_table)
        z.check(h)
        E, F, S, P, T = z.inner(h, pure_left)
        assert z.all ^ F == 1 << z.root
        assert z.all ^ E == z.val(lambda t: (t & right) == right and t & left)
        y_copy = z.val(lambda t: (t & right) == right and 0 < t & left <= y)
        assert T & ~E == y_copy
        for a in worlds(y):
            assert z.at(S, a | right) == z.at(u, a)
            assert z.at(P, a | right) == z.at(v, a)
        E2, F2, *_ = z.inner(h, pure_right)
        assert z.all ^ F2 == 1 << z.root
        assert z.all ^ E2 == z.val(lambda t: (t & left) == left and t & right)
        p = h | C | ((h & pure_right) << c)
        out.check(p)
        gamma, phi, FF, d, N, L = out.outer(p, C)
        assert gamma == phi == out.all
        assert out.all ^ FF == 1 << out.root
        for upper, lower in ((d, h), (N, pure_left), (L, pure_right)):
            assert (upper >> c) & z.all == lower
        swapped = d & N
        g2, _, ff2, d2, n2, l2 = out.outer(swapped, C)
        assert (g2, ff2, d2, n2, l2, d2 & n2) == (gamma, FF, d, L, N, p)
        checked += 1
    return checked


def five_codes():
    m = Model(15)
    z0 = [m.all, 0, m.val(lambda t: t.bit_count() == 1), 1 << 1, (1 << 1) | (1 << 2)]
    got = []
    for z in z0:
        nz = m.neg(z)
        nnz = m.neg(nz)
        got.append(''.join(str(int(m.at(v))) for v in (z, nz, nnz, m.imp(nnz, z))))
    assert got == ['1011', '0101', '0010', '0001', '0000']
    return got


def antichain_codes(end):
    universe = set(range(1, end + 1))
    cones = {i: set(range(1, i-1)) | {i} for i in universe}
    def imp(a, b):
        return {i for i in universe if not cones[i] & (a - b)}
    psi = {1}
    phi = imp(psi, set())
    prev = set()
    for i in range(1, end + 1):
        assert psi - prev == {i}
        assert phi == {j for j in universe if j < i or j == i+1}
        prev, psi, phi = psi, phi | psi, imp(phi, psi)
    return end


if __name__ == "__main__":
    print("Five codes:", five_codes())
    print("Index tests:", antichain_codes(96))
    print("Comparable dense pairs on M2 and M3 with proper u:",
          [inner_outer(n) for n in (2, 3)])
    print("All table checks passed.")
