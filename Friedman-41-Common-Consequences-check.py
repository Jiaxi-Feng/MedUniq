"""Finite checks for Common Consequences. Requires only Python 3.9+.

The matching computation is independent of the two counting formulas.
For the models we evaluate implication on every nonempty subset directly.
No claim about completeness for arbitrary premises is tested here.
"""
from itertools import combinations, product
from math import comb


def width(points):
    """Width via minimum chain cover, using a bipartite maximum matching."""
    smaller = {x: [y for y in points if x != y and not (y & ~x)]
               for x in points}
    match = {}

    def augment(x, seen):
        for y in smaller[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in match or augment(match[y], seen):
                match[y] = x
                return True
        return False

    for x in sorted(points):
        augment(x, set())
    return len(points) - len(match)


def bound(n):
    return comb(n, (n + 1) // 2) - (1 if n % 2 else 2)


def check_widths():
    count = 0
    for n in range(3, 10):
        widths = []
        for a in range(1, n // 2 + 1):
            first = (1 << a) - 1
            points = [u for u in range(1, (1 << n) - 1)
                      if u & first and u & ~first]
            widths.append(width(points))
            count += 1
        assert max(widths) == widths[-1] == bound(n), (n, widths)
    return count


class Cube:
    def __init__(self, n):
        self.n = n
        self.root = (1 << n) - 1
        self.points = set(range(1, self.root + 1))
        self.sub = {u: {v for v in self.points if v & ~u == 0}
                    for u in self.points}

    def imp(self, left, right):
        return {u for u in self.points if self.sub[u].isdisjoint(left - right)}

    def persistent(self, value):
        return all(self.sub[u] <= value for u in value)

    def verify(self, h, u, v, ps, edges, exact):
        nh = self.imp(h, set())
        nnh = self.imp(nh, set())
        assert nh <= u and nnh <= v
        if exact:
            assert (u, v) == (nh, nnh)
        q = u | v
        rs = [self.imp(p, q) for p in ps]
        b = set().union(*ps, *rs)
        assert all(self.persistent(val) for val in [h, u, v, q, b] + ps + rs)
        assert all(ps[i] & ps[j] <= q for i, j in edges)
        for p, r in zip(ps, rs):
            assert self.imp(self.imp(p, q), r) == self.points
        assert self.root not in b
        assert all(p - q for p in ps)


def check_models():
    total = 0
    for n in range(3, 9):
        f = Cube(n)
        for a in range(1, n // 2 + 1):
            h = {1 << j for j in range(a, n)}
            nh = f.imp(h, set())
            nnh = f.imp(nh, set())
            mixed = f.points - nh - nnh
            for exact in [True, False]:
                if not exact and a != n // 2:
                    continue
                k = 2 if exact else (n + 1) // 2
                small = {s for s in f.points if bin(s).count('1') < k}
                names = [s for s in mixed if bin(s).count('1') == k]
                assert len(names) == (a * (n - a) if exact else bound(n))
                ps = [f.sub[s] for s in names]
                u = nh if exact else nh | small
                # The largest complete graph and a graph reusing a color.
                f.verify(h, u, nnh, ps, combinations(range(len(ps)), 2), exact)
                ps.append(ps[0])
                edges = [(i, j) for i, j in combinations(range(len(ps)), 2)
                         if ps[i] != ps[j]]
                f.verify(h, u, nnh, ps, edges, exact)
                total += 2
    # The more specific three-endpoint valuation in the example.
    f = Cube(3)
    f.verify({4}, {1, 2, 3}, {4}, [{1, 2, 4, 5}, {1, 2, 4, 6}],
             [(0, 1)], True)
    return total + 1


def check_flags():
    """Exhaust all choices for two rows, two classes and a pair of base copies.

    Restriction and selection require preserving the OTHER active sets.
    This checks the combinatorial identities independently of the logic L.
    """
    checks = 0
    rows = frozenset([0, 1])
    subsets = [frozenset([0]), frozenset([1]), rows]
    for supports in product(subsets, repeat=2):
        endpoints = [(a, b) for a in rows for b in (-2, -1)]
        endpoints += [(a, i) for i, support in enumerate(supports) for a in support]

        def data(u):
            s = {a for a, _ in u}
            c = {a for a in s if (a, -2) not in u or (a, -1) not in u}
            active = [{a for a in s & supports[i] if a in c or (a, i) not in u}
                      for i in range(2)]
            return s, c, active

        for mask in range(1, 1 << len(endpoints)):
            u = {e for i, e in enumerate(endpoints) if mask & (1 << i)}
            s, c, active = data(u)
            for e in u:
                sv, cv, av = data(u - {e})
                assert c & sv <= cv
                assert all(active[i] & sv <= av[i] for i in (0, 1))
            for t in subsets:
                if not t <= s:
                    continue
                ut = {e for e in u if e[0] in t}
                assert data(ut) == (t, c & t, [a & t for a in active])
                for i in (0, 1):
                    if not t <= supports[i]:
                        continue
                    v = ut - {(a, i) for a in t - c}
                    sv, cv, av = data(v)
                    assert (sv, cv) == (t, c & t)
                    assert av[i] == t and av[1-i] == active[1-i] & t
                    checks += 1
    return checks


if __name__ == '__main__':
    print('Witness selections:', check_flags())
    print('Width computations:', check_widths())
    print('Models checked:', check_models())
