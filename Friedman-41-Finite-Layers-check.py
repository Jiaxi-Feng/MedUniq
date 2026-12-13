"""Check the full-support maps used in the finite layer argument.

States 0, 1, 2 stand for a pair contracted to 0, contracted to 1, and intact.
The tests enumerate all comparable pairs of states for each listed map.
"""
from itertools import product


def verify(n, value, strict, check_projection=None):
    states = list(product((0, 1, 2), repeat=n))
    values = {s: value(s) for s in states}
    assert values[(2,) * n] == "r"
    assert set(values.values()) == set(strict)
    pairs = 0
    for s, label in values.items():
        images = set()
        for t in product(*[(0, 1, 2) if a == 2 else (a,) for a in s]):
            images.add(values[t])
            pairs += 1
        assert images == {label} | strict[label], (s, label, images)
    if check_projection:
        for i, project in check_projection.items():
            known = {}
            for s, label in values.items():
                rest = s[:i] + s[i+1:]
                assert known.setdefault(rest, project(label)) == project(label)
    return len(states), pairs


def single_side(k):
    n = max(k, 2)
    def value(s):
        moved = [i for i, a in enumerate(s) if a != 2]
        if not moved:
            return "r"
        if len(moved) == 1 and moved[0] < k and s[moved[0]] == 0:
            return moved[0]
        if 0 in s[:k]:
            return "t0"
        return "t1" if 2 not in s[:k] else "q"
    strict = {"r": {"q", "t0", "t1"} | set(range(k)),
              "q": {"t0", "t1"}, "t0": set(), "t1": set()}
    strict.update({i: {"t0"} for i in range(k)})
    projection = {1: lambda v: {"r": "low", "q": "low", 0: 0, "t0": 0, "t1": 1}[v]}
    return verify(n, value, strict, projection if k == 1 else None)


def both_sides():
    def value(s):
        if s[0] == 2:
            return "r" if s[1] == 2 else "q"
        return ("y" if s[1] == 2 else "t") + str(s[0])
    strict = {"r": {"q", "y0", "y1", "t0", "t1"}, "q": {"t0", "t1"},
              "y0": {"t0"}, "y1": {"t1"}, "t0": set(), "t1": set()}
    projections = {0: lambda v: v not in ("r", "y0", "y1"),
                   1: lambda v: "low" if v in ("r", "q") else v[-1]}
    return verify(2, value, strict, projections)


def greatest(sizes):
    blocks = [(i, j) for i, k in enumerate(sizes) for j in range(k)]
    def value(s):
        changes = [(i, a % sizes[i]) for i, a in enumerate(s) if a != 2]
        if len(changes) > 1:
            return "t"
        return changes[0] if changes else "r"
    strict = {"r": set(blocks) | {"t"}, "t": set()}
    strict.update({p: {"t"} for p in blocks})
    def project(i):
        return lambda v: v == "r" or (v != "t" and v[0] == i)
    return verify(len(sizes), value, strict, {i: project(i) for i in range(len(sizes))})


if __name__ == "__main__":
    tests = [both_sides()]
    tests.extend(single_side(k) for k in range(1, 10))
    for n in range(2, 7):
        tests.extend(greatest(sizes) for sizes in product((1, 2), repeat=n))
    print("Maps:", len(tests))
    print("States:", sum(k for k, _ in tests))
    print("Comparable pairs:", sum(k for _, k in tests))
    print("All image, successor and projection checks passed.")
