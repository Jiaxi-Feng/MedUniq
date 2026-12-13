"""Direct Kripke checks for both translations, Python 3.9+.

Colors and worlds are bit masks. A truth set has bit y set exactly when
the formula holds at the nonempty subset y. The singletons of a model
are its endpoints. The tests use no external library.
"""
from functools import reduce
from itertools import product
from operator import and_, or_

# Each entry (e, j) uses color e and the bit of the variable z_j.
PAIRS = [((1, 1), (2, 2)), ((3, 1), (4, 4)),
         ((3, 2), (5, 1)), ((5, 4), (6, 2))]
MAIN = 7
COLORS = set(range(8))
VARIABLES = (1, 2, 4)


def subsets(y):
    z = y
    while z:
        yield z
        z = (z - 1) & y


class Frame:
    def __init__(self, size):
        self.root = (1 << size) - 1
        self.points = range(1, self.root + 1)
        self.top = (1 << (self.root + 1)) - 2
        self.below = [sum(1 << z for z in subsets(y)) for y in range(self.root + 1)]

    def imp(self, a, b):
        bad = a & ~b
        return sum(1 << y for y in self.points if not (self.below[y] & bad))

    def nn(self, a):
        return self.imp(self.imp(a, 0), 0)

    def iff(self, a, b):
        return self.imp(a, b) & self.imp(b, a)

    def persistent(self, a):
        return all(not (a >> y & 1) or not (self.below[y] & ~a) for y in self.points)


def read(frame, z):
    # Evaluate the formulas themselves, without identifying their truth
    # sets with colors or with the main subsets in advance.
    s = {}
    for e in COLORS:
        literals = [z[j] if j & e else frame.imp(z[j], 0) for j in VARIABLES]
        s[e] = frame.nn(reduce(and_, literals))

    def condition(colors):
        return frame.nn(reduce(or_, (s[e] for e in colors), 0))

    g = reduce(or_, (condition(COLORS - {e}) for e in COLORS))
    selected = {(e, j): frame.imp(condition({MAIN, e}), z[j])
                for pair in PAIRS for e, j in pair}
    gamma = old = frame.top
    translated = []
    for left, right in PAIRS:
        b, bp = selected[left], selected[right]
        gamma &= frame.iff(g | b, g | bp)
        old &= g | frame.iff(b, bp)
        translated.append(g | b)
    return g, gamma, old, translated


def run(size, extras=()):
    # The first size endpoints are the main color.
    extra = tuple(range(7)) + tuple(extras)
    source, target = Frame(size), Frame(size + len(extra))
    support = {}
    for y in target.points:
        support[y] = ({MAIN} if y & source.root else set()) | {
            color for i, color in enumerate(extra) if y & (1 << (size+i))}
    full = [y for y in target.points if support[y] == COLORS]
    g_expected = target.top ^ sum(1 << y for y in full)

    def lift(truth):
        return g_expected | sum(1 << y for y in full if truth >> (y & source.root) & 1)

    valuations = [v for v in range(0, source.top+1, 2) if source.persistent(v)]
    lifted = {v: lift(v) for v in valuations}
    assert lifted[0] == g_expected
    # Every possible pair of truth sets of subformulas on the old model.
    for a, b in product(valuations, repeat=2):
        assert lifted[a & b] == lifted[a] & lifted[b]
        assert lifted[a | b] == lifted[a] | lifted[b]
        assert lifted[source.imp(a, b)] == target.imp(lifted[a], lifted[b])

    constant = {j: 0 for j in VARIABLES}
    for y, seen in support.items():
        if len(seen) == 1:
            for j in VARIABLES:
                if next(iter(seen)) & j:
                    constant[j] |= 1 << y

    # Each pair (e,j) can be tested independently. Changing any other
    # pair cannot affect the value of z_j on the face of colors {7,e}.
    masks = []
    for pair in PAIRS:
        masks.append([{j: sum(1 << y for y in target.points if
                              support[y] == {MAIN, e} and v >> (y & source.root) & 1)
                       for e, j in pair} for v in valuations])
    # This particular table uses two different j in each pair.
    assert all(len(masks[i][0]) == 2 for i in range(4))
    assert len({slot for pair in PAIRS for slot in pair}) == 8
    for i, pair in enumerate(PAIRS):
        for k, v in enumerate(valuations):
            z = {j: constant[j] | masks[i][k].get(j, 0) for j in VARIABLES}
            assert all(target.persistent(a) for a in z.values())
            g, gamma, old, translated = read(target, z)
            assert g == g_expected and gamma == target.top
            assert translated == [lifted[v if r == i else 0] for r in range(4)]
            if not v:
                assert old != target.top

    # Independently combine all four assignments and check the full faces.
    lookups = {}
    for e, j in (slot for pair in PAIRS for slot in pair):
        lookups[e, j] = [1 << sum(1 << t for t in range(size+len(extra))
                                  if y >> t & 1 and (t < size or extra[t-size] == e))
                         for y in full]
    count = 0
    for indices in product(range(len(valuations)), repeat=4):
        z = constant.copy()
        for i, k in enumerate(indices):
            for j, mask in masks[i][k].items():
                z[j] |= mask
        for i, pair in enumerate(PAIRS):
            for e, j in pair:
                for pos, y in enumerate(full):
                    assert bool(z[j] & lookups[e, j][pos]) == bool(
                        valuations[indices[i]] >> (y & source.root) & 1)
        count += 1
    print(f"M_{size} -> M_{size+len(extra)}: {count} valuations, "
          f"{len(full)} full points, {len(valuations)**2} implication tests")
    return count


def check_one_letter(colors):
    """Enumerate every persistent r with K <= r <= J_0 for these colors."""
    frame = Frame(len(colors))
    palette = set(range(5))
    assert set(colors) == palette
    main_size = colors.count(0)
    assert colors[:main_size] == (0,) * main_size
    source = Frame(main_size)
    pairs = [({0, 1, 2}, {0, 3, 4}), ({0, 1, 3}, {0, 2, 4}),
             ({0, 1, 4}, {0, 2, 3})]
    triples = [d for pair in pairs for d in pair]
    supports = {y: {c for j, c in enumerate(colors) if y >> j & 1}
                for y in frame.points}
    full = [y for y, s in supports.items() if s == palette]
    g = frame.top ^ sum(1 << y for y in full)
    k = sum(1 << y for y, s in supports.items() if all(not d <= s for d in triples))
    j0 = k | sum(1 << y for y, s in supports.items() if s in triples)

    # Different triples are incomparable. Enumerate r separately on each.
    # r below a triple is already fixed by K.
    choices = []
    for d in triples:
        exact = [y for y, s in supports.items() if s == d]
        guard = sum(1 << y for y, s in supports.items() if s <= d)
        options = []
        for mask in range(1 << len(exact)):
            piece = sum(1 << y for i, y in enumerate(exact) if mask >> i & 1)
            if frame.persistent(k | piece):
                reading = g | frame.imp(guard, k | piece)
                options.append((piece, reading))
        choices.append(options)

    vals = [v for v in range(0, source.top + 1, 2) if source.persistent(v)]
    lifted = {v: g | sum(1 << y for y in full if v >> (y & source.root) & 1)
              for v in vals}
    for a, b in product(vals, repeat=2):
        assert lifted[source.imp(a, b)] == frame.imp(lifted[a], lifted[b])

    seen = set()
    count = 0
    for rows in product(*choices):
        count += 1
        if any(rows[i][1] != rows[i + 1][1] for i in (0, 2, 4)):
            continue
        r = reduce(or_, (v for v, _ in rows), k)
        assert frame.persistent(r) and k & ~r == 0 and r & ~j0 == 0
        outputs = tuple(rows[i][1] for i in (0, 2, 4))
        assert outputs not in seen
        seen.add(outputs)
        for d, (_, b) in zip(triples, rows):
            guard = sum(1 << y for y, s in supports.items() if s <= d)
            assert b == g | frame.imp(guard, r)
    assert seen == set(product(lifted.values(), repeat=3))
    print(f"Colors {colors}: {count} possible valuations of r, "
          f"{len(seen)} satisfy the full premise.")
    return count, len(seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O. These checks need assertions.")
    assert run(1) == 16
    assert run(2, (1, 2)) == 625
    assert run(3) == 130321
    check_one_letter((0, 0, 1, 2, 3, 4))
    check_one_letter((0, 1, 1, 2, 2, 3, 4))
    print("All checks passed. Incorrect guard placement rejected.")
