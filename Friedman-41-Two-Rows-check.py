"""Finite tests for Friedman-41-Two-Rows.tex and the comparison argument.

Run with Python 3.9 or later. Reuses the truth-set operations in the
companion three-letter check. No LaTeX or external libraries are needed.
"""

from itertools import permutations, product
from pathlib import Path
from runpy import run_path

Frame = run_path(str(Path(__file__).with_name("Friedman-41-Three-Letters-check.py")))["Frame"]
I = (0, 1, 2)


def evaluate(frame, h, r):
    """Return the truth sets of Lambda, J, and the three translations."""
    s = frame.nn(h)
    g = s | frame.imp(h, 0)
    b = g | frame.imp(s, h)
    c = [frame.imp(v, g) for v in r]
    e_any = 0
    j_guard = 0
    for i in I:
        e_any |= c[i] & r[(i + 1) % 3] & r[(i + 2) % 3]
        j_guard |= frame.imp(c[i], b)
    premise = frame.imp(g, r[0] & r[1] & r[2]) & frame.imp(b, e_any)
    answers = []
    for j in I:
        u, v = [j_guard | frame.imp(c[i], r[j]) for i in I if i != j]
        premise &= frame.iff(u, v)
        answers.append(u)
    return premise, j_guard, answers


def test_reduction(n, independent=False):
    source, frame = Frame(n), Frame(n + 6)
    y = source.root
    x = frame.root ^ y
    groups = [3 << (n + 2 * i) for i in I]

    def truth(predicate):
        return sum(1 << u for u in frame.points if predicate(u))

    h = truth(lambda u: bool(u & x) and u & (u - 1) == 0)
    g = truth(lambda u: not (u & y and u & x))
    j_guard = truth(lambda u: not u & y or u & x != x)
    values = [v for v in range(0, source.top + 1, 2) if source.persistent(v)]
    lift = {v: j_guard | truth(lambda u: v >> (u & y) & 1) for v in values}
    assert lift[0] == j_guard
    for a, b in product(values, repeat=2):
        assert lift[a & b] == lift[a] & lift[b]
        assert lift[a | b] == lift[a] | lift[b]
        assert lift[source.imp(a, b)] == frame.imp(lift[a], lift[b])

    # Each block i can assign two letters r_j on the sets containing
    # both new endpoints in that block and no other new endpoint.
    pieces = {}
    for i, group in enumerate(groups):
        for v in values:
            pieces[i, v] = truth(
                lambda u: (u & x) in (group & -group, group ^ (group & -group))
                or ((u & x) == group and bool(v >> (u & y) & 1))
            )
            assert frame.persistent(g | pieces[i, v])
    assert frame.persistent(h)
    accepted = count = 0
    for vals in product(values, repeat=(6 if independent else 3)):
        count += 1
        r = []
        match = True
        for j in I:
            a, b = vals[2*j:2*j+2] if independent else (vals[j], vals[j])
            match &= a == b
            i, k = [i for i in I if i != j]
            r.append(g | pieces[i, a] | pieces[k, b])
        premise, guard, translated = evaluate(frame, h, r)
        assert guard == j_guard
        assert (premise == frame.top) == match
        if match:
            accepted += 1
            assert translated == [lift[v] for v in (vals[::2] if independent else vals)]
    assert accepted == len(values)**3
    print(f"M_{n} -> M_{n+6}: {accepted}/{count} satisfy Lambda, "
          f"{len(values)**2} implication tests.")


def test_comparisons():
    """Test all outgoing choices with one or two vertices per color."""
    total = 0
    for sizes in product((1, 2), repeat=4):
        colors = [i for i, n in enumerate(sizes) for _ in range(n)]
        vertices = list(range(len(colors)))
        # Guess a designated outgoing edge per vertex, as in the proof.
        targets = [[w for w in vertices if colors[w] == (colors[v]+1) % 4]
                   for v in vertices]
        triples = [(a, b, c) for a, b, c in permutations(vertices, 3)
                   if len({colors[a], colors[b], colors[c]}) == 3]
        for choices in product(*targets):
            edges = set(enumerate(choices))
            # All completions are ruled out once transitivity forces
            # two opposite edges. Edges within a color are never used.
            while True:
                added = {(a, c) for a, b, c in triples
                         if (a, b) in edges and (b, c) in edges} - edges
                if not added:
                    break
                edges |= added
            assert any((b, a) in edges for a, b in edges)
            total += 1
    print(f"Comparison lemma: {total} choices of outgoing edges ruled out.")


# Fast operations on truth sets for the iterated four-letter translation.
# A bit at position u denotes the nonempty endpoint set with mask u.
SLOTS = [((0, 1), (1, 0)), ((0, 2), (2, 0)),
         ((1, 2), (3, 0)), ((2, 1), (3, 1))]


class Cube:
    def __init__(self, size):
        self.root = (1 << size) - 1
        self.top = (1 << (self.root + 1)) - 2
        self.masks = []
        for i in range(size):
            step = 1 << i
            self.masks.append((step, (self.top + 1) // ((1 << step) + 1)))

    def imp(self, a, b):
        bad = a & ~b
        for step, low in self.masks:
            bad |= (bad & low) << step
        return self.top ^ bad

    def nn(self, a):
        return self.imp(self.imp(a, 0), 0)


def rank_step(f, inputs, bottom):
    # Interpret formulas by the current four truth sets in [bottom,top].
    h, *r = inputs
    t = f.imp(h, bottom)
    s = f.imp(t, bottom)
    g = s | t
    b = g | f.imp(s, h)
    any_e = bottom
    guard = bottom
    c = []
    for i in range(4):
        e = f.top
        for j in I:
            e &= f.imp(r[j], g) if i == j else r[j]
        any_e |= e
        c.append(f.imp(b, e))
        guard |= f.imp(c[-1], b)
    premise = f.imp(g, r[0] & r[1] & r[2]) & f.imp(b, any_e)
    outputs = []
    for pair in SLOTS:
        u, v = [guard | f.imp(c[i], r[j]) for i, j in pair]
        premise &= f.imp(u, v) & f.imp(v, u)
        outputs.append(u)
    return premise, outputs, guard


def test_rank(n):
    # The 4n nonzero parameter assignments occur twice each, and the
    # zero assignment once. Parameters are false off the singletons.
    f = Cube(8*n + 1)
    k = (4*n).bit_length()
    labels = [0] + [i for i in range(1, 4*n + 1) for _ in range(2)]
    p = [sum(1 << (1 << j) for j, code in enumerate(labels) if code >> l & 1)
         for l in range(k)]

    def singleton_code(code):
        atoms = f.top
        for l, val in enumerate(p):
            atoms &= val if code >> l & 1 else f.imp(val, 0)
        return f.nn(atoms)

    codes = [singleton_code(a) for a in range(4*n+1)]
    inputs = [0]*4
    y = codes[0]
    table = {key: j for j, pair in enumerate(SLOTS) for key in pair}
    for stage in range(n):
        h = 0
        block = range(1 + 4*stage, 5 + 4*stage)
        for a in block:
            h |= codes[a] & p[(a & -a).bit_length()-1]
        s = f.nn(h)
        g = s | f.imp(h, 0)
        b = g | f.imp(s, h)
        r = [g]*3
        for i, a in enumerate(block):
            for l in I:
                if i == l:
                    continue
                inner = inputs[table[i, l]] if (i, l) in table else 0
                r[l] |= f.nn(codes[a] | y) & (b | f.imp(y, inner))
        inputs = [h] + r
        y = f.nn(y | s)
    assert y == f.top
    bottom = 0
    for stage in range(n):
        premise, inputs, bottom = rank_step(f, inputs, bottom)
        assert premise == f.top
        assert bottom >> f.root == 0
        # All eight endpoints assigned at each removed stage are
        # required, together with a nonempty subset of the rest.
        assert bin(f.top ^ bottom).count("1") == (1 << (8*(n-stage-1)+1))-1
    print(f"Iteration {n}: {k} parameters on M_{8*n+1}, "
          f"{f.root} points, all translated premises verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These tests need assertions. Do not use -O.")
    test_reduction(1)
    test_reduction(2, independent=True)
    test_reduction(3)
    test_comparisons()
    test_rank(1)
    test_rank(2)
    print("All checks passed.")
