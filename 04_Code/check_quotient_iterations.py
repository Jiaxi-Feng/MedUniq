"""Check finite identities used in quotient-iterations.tex.

Run in Python 3.10 or newer with assertions enabled. Bit i of an upset
represents membership of point i. Labels are in reverse topological order.
Examples test the algebra of the substitution formulas, not the existence
of a strict H, nor the hypotheses of the conditional theorems.
"""
from itertools import product
from functools import lru_cache


def orders(n, cones=()):
    i = len(cones)
    if i == n:
        yield cones
        return
    for u in range(1 << i):
        if all((u >> j) & 1 == 0 or u & v == v for j, v in enumerate(cones)):
            yield from orders(n, cones + (u | (1 << i),))


def check(cones):
    full = (1 << len(cones))-1
    values = tuple(x for x in range(full+1)
                   if all(not x >> i & 1 or x & c == c for i, c in enumerate(cones)))

    @lru_cache(None)
    def imp(x, y):
        return sum(1 << i for i, c in enumerate(cones) if not c & x & ~y)

    def state(r, u, v):
        a, b = imp(r, u), imp(r, v)
        e = r | (a & b)
        return (a, b, e, (r | u) & e, (r | v) & e)

    def beta(r, u, v):
        h, k, e, t, w = state(r, u, v)
        def star(x):
            return e & imp(x, r)
        def reg(x):
            return star(star(x))
        a, b = reg(t), reg(w)
        f = b
        g = reg((a & star(b)) | (star(a) & b))
        return h & f, k & g

    triples = corners = fixes = 0
    for r, u, v in product(values, repeat=3):
        triples += 1
        # The factorization of an implication with a changed bottom.
        assert r | imp(u, v) == imp(r | u, r | v) & (r | imp(r, imp(u, v)))
        if u & r == u and imp(r, u) == u:
            for t in values:
                if t & r != v & r:
                    continue
                c = imp(v, u)
                assert c == imp(t, u) and c & v == c & t
                fixes += 1
        a, b, e, t, w = state(r, u, v)
        assert (a & t, b & w) == (e & u, e & v)
        z = beta(r, u, v)
        for _ in range(3):
            z = beta(r, *z)
        assert z == beta(r, u, v)
        if r != full and u in (r, full) and v in (r, full):
            assert z == (v, full if u != v else r)
        if len(cones) <= 4:
            # All interval tuples, for the full corner rather than
            # just the three-cycle.
            interval = [x for x in values if r & x == r and e & x == x]
            for f, g in product(interval, repeat=2):
                assert state(r, a & f, b & g) == (a, b, e, f, g)
                corners += 1
    return triples, corners, fixes


def boolean_tables():
    tables = list(product(range(4), repeat=4))
    def read(table, mask):
        # Two disjunctive normal forms over the two-element algebra.
        a, b = mask >> 1, mask & 1
        return sum(1 << bit for bit in range(2)
                   if any(a == i >> 1 and b == i & 1 and table[i] >> bit & 1
                          for i in range(4)))
    actions = {t: tuple(read(t, i) for i in range(4)) for t in tables}
    assert len(set(actions.values())) == 256
    for t, u in product(tables, repeat=2):
        v = tuple(u[t[i]] for i in range(4))
        assert actions[v] == tuple(actions[u][j] for j in actions[t])
    print('All 256 Boolean actions, 65536 compositions OK')


def iteration_examples(n):
    top = (1 << n)-1
    cones = [(1 << i) | ((1 << max(0, i-1))-1) for i in range(n)]
    first, second = 2, 1
    for i in range(1, n+1):
        assert second == (1 << i)-1
        assert first == top & ((1 << i) | ((1 << (i-1))-1))
        first, second = (sum(1 << j for j, c in enumerate(cones)
                             if not c & first & ~second), first | second)
    for m in range(2, n+1):
        def step(x):
            return max([x] + [min(m if i <= x else x, i+1) for i in range(m)])
        assert [step(i) for i in range(m+1)] == list(range(1, m+1)) + [m]
    print(f'Positive iteration and chain tests through {n} OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(1, 6):
        data = [check(c) for c in orders(n)]
        totals = tuple(map(sum, zip(*data)))
        print(f'{len(data)} posets of size {n} in reverse topological numbering, '
              f'triples, extra interval tuples and fixed masks = {totals}')
    boolean_tables()
    iteration_examples(64)
