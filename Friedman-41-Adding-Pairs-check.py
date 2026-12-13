"""Finite checks of the status calculation and the two new maximal sets.

For each of the 25 valuations on M_2 the original list is {p1,p2,⊥,
p1→p2,p2→p1}. The checked extension includes every subformula of the
tests and of all three translations. The count can be tested when the
original model has at least two types. No finite example tests the
existence of a minimal failure.
"""
from itertools import product


def subs(mask):
    n = mask
    while n:
        yield n
        n = (n - 1) & mask


def profiles(n, formulas):
    types = {x: tuple(x in f for f in formulas) for x in range(1, n + 1)}
    return types, {x: frozenset(types[t] for t in subs(x)) for x in types}


def count(profile, root):
    proper = {profile[x] for x in subs(root) if profile[x] < profile[root]}
    return sum(not any(w < u for u in proper) for w in proper)


def implies(frame, a, b):
    return {x for x in frame if not any(y in a - b for y in subs(x))}


def check(inputs):
    old = {1, 2, 3}
    data = [*inputs, set(), implies(old, *inputs), implies(old, *inputs[::-1])]
    t, v = profiles(3, data)
    frame = set(range(1, 64))
    formulas = [set()]

    def record(a):
        formulas.append(a)
        return a

    def imp(a, b):
        return record(implies(frame, a, b))

    def neg(a):
        return imp(a, set())

    def nn(a):
        return neg(neg(a))

    def present(x, s):
        mask = (3, 12)[s]
        return (x & mask) == mask

    inactive = {x for x in frame if not any(present(x, s) for s in (0, 1))}
    p = record({x for x in inactive if x < 16})
    r = record({1, 2, 3})
    q = [record(inactive | {x for x in frame if x < 16 or x >> 4 in a}) for a in inputs]
    colors = [record(p & r), record(p & neg(r))]
    only = [nn(c) for c in colors]
    omit = [nn(record(c | neg(p))) for c in colors]
    g = [record(nn(p) | imp(h, p)) for h in only]
    both = record(g[0] | g[1])
    read = [[imp(omit[s], record(g[s] | a)) for a in q] for s in (0, 1)]
    full = [[record(both | a) for a in row] for row in read]
    assert full[0] == full[1]
    assert both == frame - {31, 47, 63}
    for row, guard in zip(read + full[:1], g + [both]):
        translated = [*row, guard, imp(*row), imp(*row[::-1])]
        for h, f in zip(data, translated):
            assert f == guard | {x for x in frame if x >> 4 in h}
    wt, w = profiles(63, formulas)
    for x in frame:
        for y in frame:
            status = lambda z: (bin(z & 3).count("1"), bin(z & 12).count("1"),
                                bool(z >> 4), t[z >> 4] if z >> 4 and z not in inactive else None)
            assert (wt[x] == wt[y]) == (status(x) == status(y))
    for i, j in product(old, repeat=2):
        assert (v[i] <= v[j]) == (w[15 + 16*i] <= w[15 + 16*j])
    if len(v[3]) > 1:
        assert count(w, 63) == count(v, 3) + 2
        return 1
    return 0


choices = [set(), {1}, {2}, {1, 2}, {1, 2, 3}]
checked = sum(check(pair) for pair in product(choices, repeat=2))
print(f"Status and readings: 25 valuations. Count with more than one type: {checked}. Checks passed.")
