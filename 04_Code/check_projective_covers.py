"""Check the explicit eliminant in projective-covers.tex. Python 3.10+.

Run without -O. This exhausts all increasing labelled rooted partial
orders through four points on a fixed collection of formulas. It checks
the Boolean readout and the two conjunctions in the eliminant against
direct implication semantics and actual root duplications. It does not
decide whether a second structurally complete logic exists.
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


def eliminant(m, f, p, q):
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
        first &= m.arrow(m.evaluate(f, p, q, no), no)
        if bit(f, s):
            second &= m.arrow(yes, no)
    return first, second


def formulas():
    seed = Random(143)
    def term(size):
        if not size:
            return seed.choice(("p", "q", "z", "0", "1", "z"))
        a = seed.randrange(size)
        return (seed.choice((">", ">", "&", "|")), term(a), term(size-a-1))
    base = ["p", "q", "z", "0", "1"]
    tests = [(">", (">", "z", "0"), "0"), ("|", "z", "p"),
             (">", (">", "p", "z"), ("|", "z", "q")),
             (">", (">", "z", "p"), (">", "p", "z"))]
    for op, a, b in product((">", "&", "|"), base, base):
        tests.append((op, a, b))
    for size in range(2, 7):
        tests.extend(term(size) for _ in range(22))
    return list(dict.fromkeys(tests))


def main():
    if not __debug__:
        raise SystemExit("Enable assertions by omitting -O.")
    tests = formulas()
    seen = additional = 0
    for n in range(1, 5):
        structures = 0
        for up in frames(n):
            structures += 1
            m = Model(up)
            vals = m.upsets()
            copies = [m.duplicate(i) for i in range(n)]
            new = 1 << n
            for p, q in product(vals, repeat=2):
                for f in tests:
                    a, b = eliminant(m, f, p, q)
                    raw = m.top
                    for z in vals:
                        raw &= m.arrow(m.evaluate(f, p, q, z), z)
                    dup = m.top
                    for i, ext in enumerate(copies):
                        p2 = p | (new if p >> i & 1 else 0)
                        q2 = q | (new if q >> i & 1 else 0)
                        if ext.evaluate(f, p2, q2, m.top) & new:
                            dup &= m.arrow(1 << i, 0)
                    assert b == dup, (up, p, q, f, b, dup)
                    assert (a & b) == (raw & dup), (up, p, q, f, a, b, raw, dup)
                    additional += int(a != a & b)
                    seen += 1
        print(f"n={n}: {structures} increasing rooted frames")
    assert additional
    print(f"{len(tests)} formulas, {seen} cases, {additional} used the second part.")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
