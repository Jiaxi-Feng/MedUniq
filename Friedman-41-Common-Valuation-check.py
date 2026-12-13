"""Exact checks for the fixed table in Friedman-41-Common-Valuation.tex.

The common part has two endpoints.  Its two letters run through all 25
persistent valuations.  Assertions use the implication clause on all
nonempty subsets.  These checks supplement the proof for arbitrary Y.
"""
from itertools import product


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask


def implies(a, b):
    bad = set()
    for t in a - b:
        bad.add(t)
        bad.update(t | s for s in subsets(top ^ t))
    return universe - bad


def negate(a):
    return implies(a, set())


def double(a):
    return negate(negate(a))


def table(markers):
    assert markers
    if markers > 15:
        if markers & 15:
            return "00", None
        markers >>= 4
    if markers in {1, 2, 4, 8, 3}:
        return "11", None
    if markers in {5, 6}:
        return "01", 0
    if markers == 9:
        return "01", 1
    if markers == 10:
        return "10", None
    return "00", None


def check(values):
    p, q, r = set(), set(), set()
    for point in universe:
        markers, common = point & 255, point >> 8
        if not markers:
            q.add(point)
            continue
        row, i = table(markers)
        if not common:
            if row[0] == "1":
                p.add(point)
            if row[1] == "1":
                q.add(point)
            if row == "11" and markers <= 15:
                r.add(point)
        elif row == "11" or (row == "01" and common in values[i]):
            q.add(point)
    for atom in (p, q, r):
        assert all(set(subsets(point)) <= atom for point in atom)

    d01, d10 = implies(q, p), implies(p, q)
    e = implies(d01 & d10, p | q)
    a = [e & d10, e]
    c = [p | q, p | q | d10]
    for s in (0, 1):
        single_copy = set(subsets(15 << (4 * s)))
        for i, triple in enumerate((7, 11)):
            assert (a[i] - c[i]) & single_copy == {triple << (4 * s)}

    j = [double((p & r) | negate(p)), double((p & negate(r)) | negate(p))]
    o = double(p) | negate(p)

    def u(h):
        return implies(double(p), h)

    g = o.copy()
    d = implies(u(q), q | o)
    reading = {}
    for s, i in product((0, 1), repeat=2):
        b = j[s] & u(a[i])
        g |= implies(b, o | u(c[i]))
        reading[s, i] = implies(b, o | u(c[i]) | d)
    assert universe - g == {255 | (z << 8) for z in (1, 2, 3)}
    for v in universe - g:
        for s, i in product((0, 1), repeat=2):
            assert (v in reading[s, i]) == (v >> 8 in values[i])


top = (1 << 10) - 1
universe = set(subsets(top))
valuations = [set(), {1}, {2}, {1, 2}, {1, 2, 3}]
for pair in product(valuations, repeat=2):
    check(pair)
print(f"{len(valuations)**2} valuations, {len(universe)} points each. Checks passed.")
