"""Finite algebra checks for kernel-generation.tex. Python >= 3.10.
Use without -O. The tested formulas include nontheorems. The tests cover
the unconditional IPC identities and do not assert a strict case for H.
The basic syntax and frame routines follow check_projective_covers.py.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random


def subformulas(f):
    if isinstance(f, str):
        return {f}
    return {f} | subformulas(f[1]) | subformulas(f[2])


def frames(n):
    """Order by a linear extension numbered from 0. Point 0 is least."""
    pairs = list(combinations(range(1, n), 2))
    for bits in range(1 << len(pairs)):
        up = [(1 << n) - 1] + [1 << i for i in range(1, n)]
        for i, (a, b) in enumerate(pairs):
            if bits >> i & 1:
                up[a] |= 1 << b
        if all(not (u >> j & 1) or not v & ~u
               for u in up for j, v in enumerate(up)):
            yield tuple(up)


class Model:
    def __init__(self, up):
        self.up = up
        self.top = (1 << len(up)) - 1

    @lru_cache(None)
    def arrow(self, a, b):
        return sum(1 << i for i, u in enumerate(self.up) if not u & a & ~b)

    def upsets(self):
        return [a for a in range(self.top + 1) if self.arrow(self.top, a) == a]

    def evaluate(self, f, p, q, z):
        if isinstance(f, str):
            return {"p": p, "q": q, "z": z, "0": 0, "1": self.top}[f]
        op, u, v = f
        x = self.evaluate(u, p, q, z)
        y = self.evaluate(v, p, q, z)
        return x & y if op == "&" else x | y if op == "|" else self.arrow(x, y)

    def duplicate(self, i):
        # Add one point whose cone is itself together with the old cone at i.
        bit = self.top + 1
        return Model(self.up + (self.up[i] | bit,))


def bit(f, s):
    if isinstance(f, str):
        return f == "1" or f in s
    op, u, v = f
    a, b = bit(u, s), bit(v, s)
    if op == "&":
        return a and b
    if op == "|":
        return a or b
    return f in s and (not a or b)


def boundary(m, f, p, q):
    # A duplicated index for two equivalent members of Lambda is harmless.
    lam = [g for g in subformulas(f)
           if g in ("p", "q") or (isinstance(g, tuple) and g[0] == ">")]
    plus = [m.evaluate(g, p, q, m.top) for g in lam]
    first = second = m.top
    for mask in range(1 << len(lam)):
        yes, no, s = m.top, 0, set()
        for j, g in enumerate(lam):
            if mask >> j & 1:
                s.add(g)
                yes &= plus[j]
            else:
                no |= plus[j]
        first &= m.evaluate(f, p, q, no)
        if not bit(f, s):
            second &= m.arrow(yes, no)
    return first, second



def coatom_variant(f, mask):
    if isinstance(f, str):
        if f not in ('p', 'q'):
            return f
        if mask >> ('p', 'q').index(f) & 1:
            return '1'
        return ('&', f, 'z')
    op, a, b = f
    return op, coatom_variant(a, mask), coatom_variant(b, mask)


def examples():
    base = ['p', 'q', '0', '1']
    tests = base + [(op, a, b) for op, a, b in product('&|>', base, base)]
    tests += [
        ('>', ('>', 'p', 'q'), ('|', 'p', 'q')),
        ('|', ('>', 'p', '0'), ('>', ('>', 'p', '0'), '0')),
        ('>', ('>', ('>', 'p', '0'), '0'), 'p'),
        ('>', ('|', ('>', 'p', 'q'), ('>', 'q', 'p')), ('|', 'p', 'q')),
    ]
    seed = Random(243)
    def gen(n):
        if not n:
            return seed.choice(['p', 'q', 'q', 'p', '0'])
        m = seed.randrange(n)
        return seed.choice('>>&|'), gen(m), gen(n-m-1)
    for n in (2, 3, 4, 5):
        tests += [gen(n) for _ in range(10)]
    return sorted(set(tests), key=str)


def check_one(m, f):
    vals = m.upsets()
    tuples = list(product(vals, repeat=2))
    shifts = [coatom_variant(f, mask) for mask in range(4)]
    d, t = {}, {}
    for pair in tuples:
        d[pair] = t[pair] = m.evaluate(f, *pair, m.top)
        for v in shifts:
            first, second = boundary(m, v, *pair)
            t[pair] &= first & second
            # Check the coatom readout at the root.
            if first & second & 1:
                assert m.evaluate(v, *pair, m.top-1) & 1
    for a, b in product(tuples, repeat=2):
        diff = (a[0] ^ b[0]) | (a[1] ^ b[1])
        # If the guard holds at the root, all points forcing d(a)
        # agree on both coordinates.
        if diff & d[a]:
            continue
        assert t[b] & ~d[a] == 0 and t[b] == t[a]
    return len(tuples)**2


def block_identity(m):
    vals = m.upsets()
    arr = m.arrow
    n = 0
    for q, r, x in product(vals, repeat=3):
        neg = arr(q, 0)
        pos = arr(neg, 0)
        e = neg | pos
        w = arr(e, r)
        assert arr(pos, x | r) == arr(pos, x | w)
        assert arr(neg, x | r) == arr(neg, x | w)
        assert w & ~arr(pos, r) == 0
        for d in vals:
            cap = e | arr(pos, d | r)
            assert cap | x | r == cap | x | w
            n += 1
    return n


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    fs = examples()
    print(f'{len(fs)} formulas')
    for n in range(1, 5):
        cases = blocks = orders = 0
        for up in frames(n):
            orders += 1
            model = Model(up)
            cases += sum(check_one(model, f) for f in fs)
            blocks += block_identity(model)
        print(f'{n} points, {orders} labelled orders, {cases} tuple comparisons, '
              f'{blocks} block comparisons OK')
