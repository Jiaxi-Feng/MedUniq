"""Finite checks for one-letter-changes.tex. Python 3.9+, no packages.
Checks examples, not the hypotheses about a possible strict intermediate logic.
"""
from itertools import combinations, product
from math import prod


def sets(xs):
    xs = tuple(xs)
    return [frozenset(t) for n in range(len(xs) + 1)
            for t in combinations(xs, n)]


def simplex(xs):
    return frozenset(sets(xs)[1:])


def implication(space, left, right):
    bad = left - right
    return frozenset(x for x in space if not any(y <= x for y in bad))


def sharp(m, k):
    teams = simplex(product(range(m), range(k)))
    whole = max(teams, key=len)
    result = set()
    for j in range(m):
        D = frozenset()
        for i in range(k):
            q = frozenset([frozenset([(j, i)])])
            D |= implication(teams, q, set())
        p = D
        equiv = implication(teams, p, D) & implication(teams, D, p)
        result |= implication(teams, equiv, p)
    assert teams - result == {whole}
    T = simplex(range(k))
    D = T - {max(T, key=len)}
    for j in range(m):
        p = D if j == 0 else frozenset()
        d = D if j == 0 else frozenset()
        equiv = implication(T, p, d) & implication(T, d, p)
        E = implication(T, equiv, p)
        assert E == (D if j == 0 else frozenset())
    assert implication(T, implication(T, T, D), T) == T


def tables(shape):
    # All critical factors are single vertices, A is p.
    U = [(i, j) for i, s in enumerate(shape) for j in range(s)]
    cells = [frozenset(enumerate(a)) for a in product(*(range(s) for s in shape))]
    proper = {u for a in cells for u in simplex(a) if u != a}
    T = simplex(U)
    guards = {a: simplex(a) for a in cells}
    answers = {}
    for E in sets(cells):
        P = frozenset(proper | set(E))
        assert all(simplex(u) <= P for u in P)
        if len(shape) >= 2:
            assert all(frozenset([u]) in P for u in U)
        for a in cells:
            read = implication(T, guards[a], P)
            assert read == frozenset(x for x in T if a in E or not a <= x)
        answers[E] = P
    for E, P in answers.items():
        for F, Q in answers.items():
            assert answers[E & F] == P & Q
            assert answers[E | F] == P | Q
    return len(answers)


def interval():
    # Four copies of two-point chains, each root below its terminal.
    # Use comparable sets of labels for a point. A terminal retains 't'
    # only. A root retains 't' and 'r'. The empty coordinate is deleted.
    U = tuple(product(range(2), repeat=2))
    K = frozenset(x for x in simplex(U) if {i for i, _ in x} == {0, 1})
    images = {}
    for x in product(range(3), repeat=len(U)):
        R = frozenset(i for i, a in zip(U, x) if a == 2)
        if R in K:
            X = frozenset((i, k) for i, a in zip(U, x) for k in range(a))
            images[X] = R
    W = frozenset(images)
    assert set(images.values()) == K
    for x in W:
        assert {images[y] for y in W if y <= x} == {z for z in K if z <= images[x]}
    up = [A for A in sets(K) if all(y in A for x in A for y in K if y <= x)]
    pull = {A: frozenset(x for x in W if images[x] in A) for A in up}
    assert len(set(pull.values())) == len(up)
    for A in up:
        for B in up:
            assert pull[implication(K, A, B)] == implication(W, pull[A], pull[B])
    # Principal upsets from the d_alpha.
    for S in K:
        D = {x for x in K if not any(a <= x and not a <= S for a in K if len(a) == 2)}
        assert D == {x for x in K if x <= S}
    return len(W), len(K), len(up)


def parity(d, n):
    F = set(a for a in product(range(d), repeat=n) if sum(a) % d == 0)
    assert len(F) == d ** (n - 1)
    for i in range(n):
        assert len({a[:i] + a[i + 1:] for a in F}) == len(F)


if __name__ == '__main__':
    for m, k in product(range(1, 4), repeat=2):
        sharp(m, k)
    print("Sharpness checked on 9 pairs through m=k=3.")
    for shape in ((1,), (2,), (3,), (2, 2), (2, 3), (2, 2, 2)):
        count = tables(shape)
        assert count == 2 ** prod(shape)
        print(shape, count, "tables checked.")
    print("Interval checks (points, images, upsets):", interval())
    for d, n in product(range(1, 6), range(1, 6)):
        parity(d, n)
    print("Rectangle lower bound checked on 25 pairs.")
