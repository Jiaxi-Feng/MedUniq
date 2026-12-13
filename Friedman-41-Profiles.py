"""Check the two-letter theorem in Friedman-41-Finite-Representation.tex.

Run with Python 3.9 or newer, without -O. A row is a two-bit mask.
A profile is the set of rows in one generated submodel. A family is
the set of all profiles in a model. No SAT solver or input file is needed.
"""

from collections import Counter
from itertools import combinations

ZERO, A, B, ONE = range(4)
MIDDLE = {A, B}


def nonempty(items):
    items = sorted(items)
    for size in range(1, len(items) + 1):
        for subset in combinations(items, size):
            yield frozenset(subset)


def le(a, b):
    return (a & b) == a


def minimum(profile):
    return next((i for i in profile if all(le(i, j) for j in profile)), None)


def colors(family):
    return {next(iter(e)) for e in family if len(e) == 1}


def admissible(family):
    """The three necessary conditions in 'A finite check'."""
    rows = frozenset.union(*family)
    if rows not in family:
        return False
    c = colors(family)
    for e in family:
        for i in e:
            if not any(f <= e and minimum(f) == i for f in family):
                return False
        for i in c:
            low = e | {i}
            high = low | {b for b in rows if le(b, i) and any(le(b, j) for j in e)}
            if not any(low <= f <= high for f in family):
                return False

    if ONE not in rows:
        return True
    required = {e for e in family if e & c == {ONE}}
    for j in family:
        if ONE not in j or any(not e <= j for e in required):
            continue
        if any({i, ONE} not in family for i in j & MIDDLE):
            continue
        if any((e & MIDDLE) - c - j for e in family if ONE in e):
            continue
        return True
    return False


def first_block(family, c):
    """The smaller family used for X_1 in the proof of the bound."""
    if ONE not in c:
        return set()
    g = {e for e in family if e & c == {ONE}}
    if frozenset.union(*g) in g:
        return g
    full = frozenset((ZERO, A, B, ONE))
    return g | {full} | {frozenset((i, ONE)) for i in MIDDLE}


def chain(sets):
    return all(e <= f or f <= e for e, f in combinations(sets, 2))


def first_model(block):
    """Apply the bounded morphism for a finite order with a top."""
    if not block:
        return [], {}
    top = frozenset((ONE,))
    root = frozenset.union(*block)
    middle = sorted(block - {top, root}, key=sorted)
    extra = 1 if len(block) == 1 or not chain(middle) else 2
    points = list(range(len(middle) + extra))
    reserve = set(points[len(middle):])
    rows = {}
    for y in nonempty(points):
        deleted = [e for i, e in enumerate(middle) if i not in y]
        image = top
        if reserve <= y and chain(deleted):
            # Reverse inclusion on profiles.
            image = min(deleted + [root], key=len)
        rows[y] = minimum(image)
    return points, rows


def model(family):
    c = colors(family)
    block = first_block(family, c)
    assert block <= family
    ones, rows = first_model(block)
    points = list(ones)
    labels = [ONE] * len(ones)
    for i in (A, B, ZERO):
        if i in c:
            for _ in range(1 if i == ZERO else 2):
                points.append(len(points))
                labels.append(i)

    for y in nonempty(points):
        if y in rows:
            continue
        d = {labels[t] for t in y}
        if ZERO in d or MIDDLE <= d:
            rows[y] = ZERO
        elif ONE not in d:
            i = next(iter(d))
            rows[y] = ZERO if len(y) == 2 and {ZERO, i} in family else i
        else:
            i = next(iter(d - {ONE}))
            z = y.intersection(ones)
            if {ZERO, i, ONE} in family:
                special = {i, ONE} in family and y == {labels.index(i), ones[0]}
                rows[y] = i if special else ZERO
            else:
                rows[y] = i if all(le(i, rows[u]) for u in nonempty(z)) else ZERO
    return points, rows


def check(family, points, rows):
    """Recover the family directly, without using the construction rules."""
    assert 1 <= len(points) <= 6
    seen = set()
    for y in nonempty(points):
        e = frozenset(rows[z] for z in nonempty(y))
        assert rows[y] in range(4)
        assert all(le(rows[y], b) for b in e), (family, y, e)
        seen.add(e)
    assert family == seen, (family, seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so all assertions run.")
    profiles = tuple(e for e in nonempty(range(4)) if minimum(e) is not None)
    counts = Counter()
    candidates = 0
    for h in nonempty(profiles):
        candidates += 1
        if admissible(h):
            x, valuation = model(h)
            check(h, x, valuation)
            counts[len(x)] += 1

    # Sharpness example. No endpoint has the empty row.
    endpoints = [A, A, B, B, ONE, ONE]
    x = list(range(len(endpoints)))
    row = {y: endpoints[next(iter(y))] if len(y) == 1 else ZERO for y in nonempty(x)}
    sharp = frozenset(frozenset(row[z] for z in nonempty(y)) for y in nonempty(x))
    assert {ZERO} not in sharp and all({ZERO, i} in sharp for i in (A, B, ONE))
    assert admissible(sharp)
    check(sharp, *model(sharp))

    assert (len(profiles), candidates, sum(counts.values())) == (13, 8191, 135)
    print(f"{len(profiles)} profiles, {candidates} candidates, {sum(counts.values())} verified families")
    print("Sizes in the construction (not minima):", sorted(counts.items()))
    print("Six-endpoint lower-bound example verified.")
