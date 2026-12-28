"""Finite regression tests for the depth construction.

Python 3.10+, standard library only. Run with assertions enabled.
The script compares complete implication-depth types on two finite
models, then checks the deeper marker formulas and the recovered
values of every input letter throughout the full-external layer.
"""
from itertools import product


def block(r):
    """Order at r, plus greatest point, pulled back onto r vertices."""
    vertices = list(range(1, r-1)) + [-1, -1]
    full = (1 << r)-1
    top = r + 1
    labels = [top]
    for w in range(1, full + 1):
        missing = sorted(v for k, v in enumerate(vertices) if not w & (1 << k))
        if not missing:
            labels.append(r)
        elif missing[0] < 0 or any(b == a+1 for a, b in zip(missing, missing[1:])):
            labels.append(top)
        else:
            labels.append(missing[0])
    for w in range(1, full+1):
        u, j = w, labels[w]
        seen = set()
        while u:
            seen.add(labels[u])
            u = (u-1) & w
        assert seen == ({top, j} | set(range(1, j-1)) if j != top else {top})
    assert labels[full ^ (1 << (r-3))] == r-2

    # Independently evaluate the relative RN recursion as truth sets.
    whole = set(range(1, full+1))
    def arrow(a, b):
        bad = a - b
        return {w for w in whole if not any((w & x) == x for x in bad)}

    e = {w for w in whole if labels[w] == top}
    psi = e | {w for w in whole if labels[w] == 1}
    phi = arrow(psi, e)
    for _ in range(1, r-2):
        psi, phi = psi | phi, arrow(phi, psi)
    sep = full ^ (1 << (r-3))
    assert full not in psi and sep in psi
    return [(int(j in {1, top}) | (2 * int(j == top))) for j in labels], psi


def closure(bits, n):
    """Union of all nonempty subteam entries, in place."""
    for i in range(n):
        t = 1 << i
        for a in range(t, len(bits), t << 1):
            for k in range(a, a+t):
                bits[k] |= bits[k-t]


def check(depth, m, truth):
    # r and r-2 have the same d-type in this example.
    r = depth+4
    marks, psi = block(r)
    n = (m+1)*r + 2
    full = (1 << n)-1
    mask = (1 << r)-1
    parts = [mask << (i*r) for i in range(m+1)]
    faces = [full ^ (1 << (i*r+r-3)) for i in range(m+1)]
    # Coordinates 0 = absent, 1,2 = old endpoints,
    # 3 = old root, 4 = new prefix.
    def make(prefix):
        h = 4 if prefix else 3
        var = [[False]*(full+1) for _ in range(h+1)]
        result = [[0]*(full+1) for _ in range(h+1)]
        ext = [0]*(full+1)
        for a in range(full+1):
            for i in range(m+1):
                z = (a & parts[i]) >> (i*r)
                ext[a] |= marks[z] << (3*i)
                if a and a == a & parts[i]:
                    ext[a] |= 4 << (3*i)
        for y, a in product(range(h+1), range(full+1)):
            if not (y or a):
                continue
            pure = not (y and a)
            w = not a
            ht = pure and (y != h if w else a != full)
            u = pure or a not in {full, faces[0]}
            if y and a in faces[1:] and prefix:
                u = (min(y, 3) in truth[faces.index(a)-1])
            var[y][a] = u
            markers = ext[a]
            if y:
                for i in range(m+1):
                    markers &= ~(4 << (3*i))
            result[y][a] = 8*markers + 4*w + 2*ht + u
        # H_i = (g_i -> G_i) -> u along the external full layer.
        if prefix:
            for i in range(1, m+1):
                candidates = [s for s in range(1, full+1)
                              if not (s & parts[i]) or ((s & parts[i]) >> (r*i)) in psi]
                for y in range(1, h+1):
                    actual = all(var[j][s] for j in up(y) for s in candidates)
                    assert actual == (min(y, 3) in truth[i-1])
        return result

    def up(y):
        return {0: [], 1: [1], 2: [2], 3: [1, 2, 3], 4: [1, 2, 3, 4]}[y]

    def improve(t, registry):
        # External subsets are closed independently for each core point.
        masks = [[1 << a for a in row] for row in t]
        masks[0][0] = 0
        for row in masks:
            closure(row, n)
        result = []
        for y, row in enumerate(t):
            out = []
            for a, v in enumerate(row):
                b = masks[0][a]
                for j in up(y):
                    b |= masks[j][a]
                out.append(registry.setdefault((v, b), len(registry)))
            result.append(out)
        return result

    x, y = make(True), make(False)
    for d in range(depth+1):
        assert x[-1][-1] == y[-1][-1], (depth, m, d, truth)
        if d < depth:
            registry = {}
            x = improve(x, registry)
            y = improve(y, registry)
    return (depth, m, (len(x)+len(y))*(1 << n)-2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for d, m, truth in [(0, 2, [{1}, {2}]), (1, 2, [{1, 2}, set()]),
                        (2, 1, [{2}]), (3, 1, [set()])]:
        print("depth, payload size, total positions:", check(d, m, truth))
