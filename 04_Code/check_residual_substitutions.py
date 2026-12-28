"""Small-model checks for Iteration in the finite residual (Python 3.10+).

No hypothesis that a separating formula exists is tested.  For the support
bound we deliberately take the source bottom, *not* an ML theorem, to test
the general splitting lemma alone.  The sharp n+2 input count for a putative
gap and the direct-limit theorem are proved on paper, not by these tests.
"""
from itertools import product
from functools import lru_cache


class Simplex:
    # Bit t is the world consisting of the set encoded by t. Bit 0 unused.
    def __init__(self, n):
        self.n = n
        self.root = (1 << n) - 1
        self.top = (1 << (self.root + 1)) - 2
        self.moves = []
        for i in range(n):
            step = 1 << i
            repeat = (self.top + 1) // ((1 << (2 * step)) - 1)
            mask = ((1 << step) - 1) * repeat
            self.moves.append((step, mask))

    @lru_cache(None)
    def arr(self, a, b):
        bad = a & ~b
        for step, low in self.moves:
            bad |= (bad & low) << step
        return self.top & ~bad

    def regular(self, vertices):
        # Teams contained in the chosen set of vertices.
        sub = vertices
        bits = 0
        while sub:
            bits |= 1 << sub
            sub = (sub - 1) & vertices
        return bits

    def upsets(self):
        return [x for x in range(0, self.top + 1, 2)
                if self.arr(self.top, x) == x]

    def guards(self, q):
        i = self.arr(q, 0)
        return self.arr(i, 0), i

    def source(self, a, b, bot):
        # (a or (a -> b)) and ((b -> bot) -> a)
        return (a | self.arr(a, b)) & self.arr(self.arr(b, bot), a)

    def test(self, q, d, h, a, b, empty=False):
        c, i = self.guards(q)
        e = c | i | self.arr(c, d)
        z = e | self.arr(i, h)
        inner = e if empty else self.source(a | e, b | e, e)
        return self.arr(self.arr(inner, z), z)

    def specialization(self):
        vals = self.upsets()
        assert len(vals) == (0, 2, 5, 19)[self.n]
        seen = off = 0
        for q, p, s, r in product(vals, repeat=4):
            c, i = self.guards(q)
            a = self.source(p, s, 0)
            left = self.test(q, r, a | r, self.arr(i, p) | r,
                             self.arr(i, s) | r)
            right = self.arr(c, r) | self.arr(i, r | a)
            assert left == right, (self.n, q, p, s, r)
            seen += 1
            off += int(left != self.top)
        return seen, off

    def orbit(self, raw, length, empty=False):
        row = list(raw)
        history = [0] * len(row)
        for n in range(length + 1):
            vals = [self.test(*block, empty=empty) for block in row]
            for j, v in enumerate(vals):
                q, *xs = raw[j]
                assert row[j][0] == (q if not n else self.guards(q)[0])
                assert row[j][1:] == tuple(x | history[j] for x in xs)
            if n == length:
                return vals[0]
            for j, v in enumerate(vals[1:]):
                history[j] |= v
            row = [(self.guards(q)[0], *(x | v for x in xs))
                   for (q, *xs), v in zip(row, vals[1:])]


def count_splitting(rounds):
    size = 1 << (rounds + 1)
    m = Simplex(size)
    raw = []
    for j in range(rounds + 1):
        vertices = sum(1 << k for k in range(size) if k >> j & 1)
        raw.append((m.regular(vertices), 0, 0, 0, 0))
    result = m.orbit(raw, rounds, empty=True)
    # Exactly the team containing every bit vector fails.
    assert m.top ^ result == 1 << m.root
    return size, m.root


def arbitrary_inputs():
    # All assignments of the marker and four data letters at each of two
    # blocks on a 2-vertex simplex, using the same data in both blocks but
    # independent markers and cyclically permuted data coordinates.
    m = Simplex(2)
    vals = m.upsets()
    seen = 0
    for a, b, d, h, q, t in product(vals, repeat=6):
        raw = [(q, d, h, a, b), (t, h, b, d, a), (q, a, d, b, h)]
        for n in range(3):
            x = m.orbit(raw, n)
            if n >= 1:
                assert x == m.top
        seen += 1
    return seen


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required. Run without -O.")
    for n in (1, 2, 3):
        total, off = Simplex(n).specialization()
        print(f"specialization M{n}: {total} assignments, {off} nontop")
    print("common disjunct recursion:", arbitrary_inputs(), "assignments")
    for n in range(4):
        vertices, teams = count_splitting(n)
        print(f"bottom source n={n}: only the full team fails "
              f"({vertices} vertices, {teams} teams)")
    print("All finite checks passed.")
