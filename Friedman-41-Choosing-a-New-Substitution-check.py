"""Finite checks for Choosing a New Substitution. No assumption about an unknown L."""

from functools import cache
from itertools import combinations_with_replacement, product


def size(u):
    return bin(u).count("1")


@cache
def subsets(u):
    """Nonempty subsets of a bit mask."""
    result = []
    v = u
    while v:
        result.append(v)
        v = (v - 1) & u
    return tuple(result)


@cache
def points(u):
    return tuple(a for a in subsets(u) if size(a) == 1)


def union(values):
    result = 0
    for v in values:
        result |= v
    return result


@cache
def persistent(d):
    level = {frozenset()}
    for a in sorted(subsets(d), key=size):
        level |= {s | {a} for s in level if all(t in s for t in subsets(a)[1:])}
    return tuple(level)


def implies(d, p, q):
    return frozenset(u for u in subsets(d) if not any(v in p - q for v in subsets(u)))


def check_map(d, root, h):
    assert h[d] == root
    for u in subsets(d):
        assert h[u] and not h[u] & ~root
        assert all(not h[u & ~a] & ~h[u] for a in points(u) if u != a)
    assert all(size(h[a]) == 1 for a in points(d))


def verify_witnesses(h, data):
    for p, q, r in data:
        marked = {u for u in h if h[u] in p - q}
        for u in h:
            if h[u] not in r:
                assert any(v in marked for v in subsets(u))


def check_one():
    """All persistent p,q,r on three endpoints, with equal or distinguished rows."""
    root = 7
    tests = set()
    for p, q in product(persistent(root), repeat=2):
        least = implies(root, p, q)
        for r in persistent(root):
            if root in r or not least <= r:
                continue
            for decorated in (False, True):
                palette = {}
                col = {}
                for a in points(root):
                    row = (a in p, a in q, a in r, a if decorated else 0)
                    col[a] = palette.setdefault(row, 1 << len(palette))
                colors = {u: union(col[a] for a in points(u)) for u in subsets(root)}
                s = colors[root]
                b = s
                for u in subsets(root):
                    if u not in r:
                        b &= colors[u]
                for w, c in product(p - q, subsets(s)):
                    t = colors[w]
                    if t & c and not t & ~(b | c):
                        tests.add((p, q, r, tuple(col.items()), w, c))
    verified = 0
    for p, q, r, palette, w, c in tests:
        col = dict(palette)
        colors = {u: union(col[a] for a in points(u)) for u in subsets(root)}
        s, t = colors[root], colors[w]
        for a in points(t & c):
            extra, spare = s + 1, 2 * (s + 1)
            d = s | extra | spare
            block, keep = t | extra, (t & c) | extra
            label = {e: e if e <= s else a for e in points(d)}
            old = {e: next(j for j in points(w if e & block else root)
                           if col[j] == label[e]) for e in points(d)}
            h = {}
            for u in subsets(d):
                used = union(label[e] for e in points(u))
                if u & keep != keep:
                    h[u] = union(old[e] for e in points(u))
                elif u & spare:
                    h[u] = union(j for j in points(root) if col[j] & used)
                else:
                    h[u] = union(j for j in points(w) if col[j] & used)
                    h[u] |= union(old[e] for e in points(u & ~block))
                assert colors[h[u]] == used
            assert h[block] == w
            check_map(d, root, h)
            for f in subsets(s):
                if c & ~f:
                    continue
                mask = union(e for e in points(d) if label[e] & f)
                for u in subsets(d):
                    if u & mask:
                        assert h[u & mask] == union(j for j in points(h[u]) if col[j] & f)
            verify_witnesses(h, [(p, q, r)])
            verified += 1
    return verified


def pair_map(root, first, second):
    """The proof of the two-index corollary in finite powerset models."""
    d = 15
    for direction in (0, 1):
        for v, w in product(first, second):
            if direction:
                v, w = w, v
            if w & ~v == 0:
                path = (points(w)[0], w, v, root)
                return "chain", {u: path[size(u) - 1] for u in subsets(d)}
    for v, w in product(first, second):
        if v & w:
            c = points(v & w)[0]
            return "common", {u: {d: root, 14: v, 13: w}.get(u, c) for u in subsets(d)}
    v, w = next(iter(first)), next(iter(second))
    h = {}
    for u in subsets(d):
        a, b = u & 3, u & 12
        left = v if a == 3 else points(v)[0] if a else 0
        right = w if b == 12 else points(w)[0] if b else 0
        h[u] = root if u == d else left | right
    return "separate", h


def check_markers(d, h, data):
    """Add two markers and test the new implication at every subset."""
    markers = (d + 1, 2 * (d + 1))
    large = d | markers[0] | markers[1]
    pp, qq, rr = set(), set(), set()
    for u in subsets(large):
        core = u & d
        present = [i for i, bit in enumerate(markers) if bit & u]
        if not core or not present:
            pp.add(u)
            qq.add(u)
            rr.add(u)
            continue
        if len(present) == 1:
            p, q, r = data[present[0]]
            if h[core] in p:
                pp.add(u)
            if h[core] in q:
                qq.add(u)
        if all(h[core] in data[i][2] for i in present):
            rr.add(u)
    assert implies(large, pp, qq) <= rr


def check_two():
    root = 7
    data = []
    for p, q in product(persistent(root), repeat=2):
        if root not in p and p - q:
            data.append((p, q, implies(root, p, q)))
    counts = dict(chain=0, common=0, separate=0)
    for t, u in product(data, repeat=2):
        kind, h = pair_map(root, t[0] - t[1], u[0] - u[1])
        check_map(15, root, h)
        verify_witnesses(h, [t, u])
        check_markers(15, h, [t, u])
        counts[kind] += 1
    return counts


def check_sharp():
    # A candidate must allow disjoint witness sets each with at least two endpoints.
    for n in range(1, 5):
        d = (1 << n) - 1
        pairs = [(a, b) for a, b in product(subsets(d), repeat=2)
                 if not a & b and min(size(a), size(b)) >= 2]
        assert bool(pairs) == (n == 4)
    data = []
    for block in (3, 12):
        p = set(subsets(block))
        q = {u for u in subsets(15) if u & block != block}
        assert all(all(a in q for a in points(u)) for u in p)
        assert implies(15, p, q) == q
        data.append((p, q, q))
    assert not data[0][0] & data[1][0]
    assert all(15 not in values for triple in data for values in triple)
    check_markers(15, {u: u for u in subsets(15)}, data)


def check_intersections():
    # Every nonempty graph on four vertices, using edges as minimal supports.
    d = 15
    pairs = [w for w in subsets(d) if size(w) == 2]
    for graph in range(1, 1 << len(pairs)):
        for i, w in enumerate(pairs):
            if not graph & (1 << i):
                continue
            p = set(subsets(w))
            q = set(points(d))
            r = implies(d, p, q)
            assert p - q == {w}
            assert all((u not in r) == (w & u == w) for u in subsets(d))
    # Two triples with a two-element intersection. If their common
    # endpoints verify the head uniformly, the intersection works.
    d = 15
    one, two = 7, 11
    assert one & two == 3
    for u, v in product(range(16), repeat=2):
        checks = not (3 & ~u) or not (3 & ~v)
        for s in subsets(one & two):
            if checks:
                assert not (s & ~u) or not (s & ~v)
    # Example with parameters in order t,u,v. Bits 1 and 2 carry a and b'.
    rows = {1: (1, 1, 0), 2: (1, 0, 1), 4: (0, 0, 0), 8: (1, 1, 1)}
    for w in (one, two):
        t, u, v = ({a for a in points(w) if rows[a][i]} for i in range(3))
        if w == two:
            t = set(subsets(w))
        xp = implies(w, t, u | v) if w == one else t
        xq = set(subsets(w)) - {w}
        assert w in xp - xq
    assert all(any(not rows[e][i] for e in points(one & two)) for i in (1, 2))
    # Duplicate a and verify all 31 points and all five endpoint rows.
    rows[16] = rows[1]
    d = 31
    w1, w2 = 7, 26
    data = []
    for w in (w1, w2):
        p = set(subsets(w)) | {1, 16}
        q = {s for s in subsets(d) if s & w != w}
        assert implies(d, p, q) == q
        data.append((p, q, q))
    u, v = ({a for a in points(d) if rows[a][i]} for i in (1, 2))
    p1, q1, r1 = data[0]
    p2, q2, r2 = data[1]
    b = p1 | p2 | r1 | r2
    assert d not in b and p1 & p2 <= u | v
    assert p1 & p2 == {1, 2, 16}
    for a in points(d):
        t0, u0, v0 = rows[a]
        raw = 1 if a == 16 else a
        assert (a in p1) == bool(raw & one and (not t0 or u0 or v0))
        assert (a in p2) == bool(raw & two and t0)
        assert (a in u, a in v) == (u0, v0)
        assert a in q1 & q2 & r1 & r2 & b
    for values in (p1, p2, u, v, q1, q2, b):
        assert all(set(subsets(s)) <= values for s in values)
    check_markers(d, {s: s for s in subsets(d)}, data)


def three_groups(root, data):
    """Cases of the three-group theorem after the common-failure test stops."""
    i3 = set(range(3))
    w = [p - q for p, q, _ in data]
    def need(v):
        return {i for i in i3 if v not in data[i][2] and v not in w[i]}
    def pick(i, below):
        return next(v for v in subsets(below) if v in w[i])
    assert all(sum(v in ds for ds in w) <= 2 for v in subsets(root))
    assert all(need(v) != i3 - {i} for i in i3 for v in w[i])
    complete = [[v for v in sorted(ds) if not need(v)] for ds in w]
    done = {i for i in i3 if complete[i]}
    def table(rows):
        h = {v: rows[size(v & 3)][size(v & 12)] for v in subsets(15)}
        return h
    def triangle(x, y, z, xy, xz, yz):
        return {1:x, 2:y, 4:z, 3:xy, 5:xz, 6:yz, 7:root}
    def contact(i, v, labels):
        j, = need(v)
        k, = i3 - {i, j}
        b = labels[k]
        d = points(b & v)[0]
        return triangle(pick(j, v), d, d, v, v, b)
    if len(done) == 2:
        i, = i3 - done
        v = min(w[i])
        j, = need(v)
        k, = done - {j}
        a = pick(j, v)
        b = complete[k][0]
        if a | b in data[i][2]:
            return "two complete", triangle(a, a, b, v, a | b, a | b)
        e = pick(i, a | b)
        return "contact from two", contact(i, e, {j:a, k:b})
    if len(done) == 3:
        for i in i3:
            for v in complete[i]:
                lost = {j for j in done if v in w[j]}
                if len(lost) == 2:
                    k, = i3 - lost
                    return "two at one point", {1:v, 2:complete[k][0], 3:root}
        labels = [ds[0] for ds in complete]
        for k in i3:
            i, j = sorted(i3 - {k})
            a, b = labels[i], labels[j]
            if a | b not in data[k][2]:
                break
        else:
            a, b, c = labels
            return "three pairs", triangle(a, b, c, a | b, a | c, b | c)
        c = pick(k, a | b)
        if need(c):
            return "first contact", contact(k, c, labels)
        aa, bb = a & c, b & c
        if aa | b not in data[i][2]:
            i, j, a, b, aa, bb = j, i, b, a, bb, aa
        if a | bb not in data[j][2]:
            e = pick(j, a | bb)
            if need(e):
                return "second contact", contact(j, e, {i:a, k:c})
            return "pair intersections", triangle(aa, a & e, bb & e, a, c, e)
        return "first table", table([[0, bb, b], [aa, c, aa | b], [a, a | bb, root]])
    assert len(done) == 1
    k, = done
    i, j = sorted(i3 - done)
    A, B = max(product(w[i], w[j]), key=lambda pair: bool(pair[0] & pair[1]))
    a, b = (min((v for v in subsets(upper) if v in w[k]), key=size)
            for upper in (A, B))
    def top(A, a, B, b):
        d = points(a & b)[0]
        return table([[0,d,b], [d,d,B], [a,A,root]])
    if a & b:
        return "shared top", top(A, a, B, b)
    if a | b in data[i][2] and a | b in data[j][2]:
        if A & B:
            return "shared row", triangle(a,b,points(A & B)[0],a | b,A,B)
        return "second table", table([[0,b,B], [a,a | b,a | B], [A,A | b,root]])
    if a | b in data[i][2]:
        i, j, A, B, a, b = j, i, B, A, b, a
    C1 = pick(i, a | b)
    e1 = pick(k, C1)
    if a | b in data[j][2]:
        h = {1:e1, 14:B, 15:root}
        for v in subsets(14):
            if v != 14:
                h[v] = b if size(v) == 2 else b & C1
                h[v | 1] = a | b if size(v) == 2 else C1
        return "one failure", h
    C2 = pick(j, a | b)
    e2 = pick(k, C2)
    if e1 & b:
        return "first shared top", top(C1,e1,B,b)
    if e2 & a:
        return "second shared top", top(A,a,C2,e2)
    assert e1 == a and e2 == b
    c, d = points(C2 & a)[0], points(C1 & b)[0]
    return "third table", table([[0,d,e2], [c,c | d,C2], [e1,C1,root]])


def verify_three(root, data, counts):
    kind, h = three_groups(root, data)
    assert h[max(h)] == root and len(h) in (3, 7, 15)
    assert all(h[v] and not h[v] & ~h[w] for w in h for v in subsets(w))
    verify_witnesses(h, data)
    counts[kind] = counts.get(kind, 0) + 1


def check_tables():
    """Require the three different 2-by-2 block constructions explicitly."""
    cases = {}
    for label, families in [
            ("first table", ((3,), (12,), (5,))),
            ("second table", ((3,), (12,), (1, 4))),
            ("third table", ((7,), (13,), (3, 12))),
            ("first contact", ((3,), (12,), (7, 16))),
            ("second contact", ((6,), (14, 56), (1, 26)))]:
        root = union(a for family in families for a in family)
        data = []
        for family in families:
            p = {u for mask in family for u in subsets(mask)}
            q = p - set(family)
            assert all(set(subsets(u)) <= q for u in q)
            data.append((p, q, implies(root, p, q)))
        verify_three(root, data, cases)
        assert label in cases, (label, cases)
    print("specified larger inputs:", cases)


def check_lower_bound(d):
    """Check every point and the two directions of the implication clauses."""
    n = 3 * 2**d
    root = (1 << n) - 1
    blocks = []
    for length in range(1, d + 1):
        width = n >> length
        blocks.append(tuple(tuple(((1 << width) - 1) << (j * width)
                                  for j in range(e, 1 << length, 2))
                            for e in (0, 1)))
    blocks.append((tuple(u for u in subsets(root) if size(u) == 2),))
    blocks.append((points(root),))
    distinct = set()
    for u in subsets(root):
        prev = False
        for layer in blocks:
            here = []
            for family in layer:
                p = any(not u & ~w for w in family)
                r = not any(w & u == w for w in family)
                assert not (prev and (p or r))
                assert (p and not r) == (u in family)
                if u == root:
                    assert not p and not r
                    distinct.add(family)
                here.append((p, r))
            assert sum(p for p, _ in here) <= 1
            prev = any(not r for _, r in here)
    assert len(distinct) == 2 * d + 2
    families = [family for layer in blocks for family in layer]
    old = []
    for family in families:
        p = frozenset(v for w in family for v in subsets(w))
        q = frozenset(u for u in subsets(root) if not any(w & u == w for w in family))
        assert implies(root, p, q) == q
        old.append((p, q, q))

    # Read every nonempty subset of the enlarged frame after adding the markers.
    m = len(old)
    full = (1 << (n + m)) - 1
    flags = bytearray(full + 1)
    for u in subsets(root):
        active = sum(1 << j for j, (p, q, r) in enumerate(old) if u not in r)
        old_b = any(u in p or u in r for p, q, r in old)
        for bits in range(1 << m):
            v = u | (bits << n)
            p = q = not bits
            if bits and not bits & (bits - 1):
                j = bits.bit_length() - 1
                p, q = u in old[j][0], u in old[j][1]
            r = not bool(bits & active)
            b = bits != (1 << m) - 1 or old_b
            flags[v] = p + 2 * q + 4 * r + 8 * b
    for bits in range(1, 1 << m):
        flags[bits << n] = 15
    assert not flags[full] & 8
    witnesses = bytearray(full + 1)
    for v in range(1, full + 1):
        mask = v
        seen = flags[v] & 3 == 1
        while mask:
            bit = mask & -mask
            mask -= bit
            y = v ^ bit
            if y:
                assert not flags[v] & ~flags[y]
                seen |= bool(witnesses[y])
        witnesses[v] = seen
        assert seen or flags[v] & 4
    return root, full


def check_residual():
    """Check the successive choices and the restoration of old roots on triples."""
    root = 7
    # At a point satisfying p, q has the same value as p -> q.
    # One representative per pair of truth sets (p, p -> q) suffices.
    choices = {}
    for p, q in product(persistent(root), repeat=2):
        if root not in p and p - q:
            r = implies(root, p, q)
            choices[p, r] = (p, q, r)
    counts = dict(recovered=0, three_groups=0)
    cases = {}
    for data in combinations_with_replacement(choices.values(), 3):
        active = [0, 1, 2]
        u = root
        previous = []
        while active:
            nxt = next((v for v in subsets(u)
                        if all(v not in data[i][2] for i in active)
                        and any(v in data[i][0] for i in active)), None)
            if nxt is None:
                break
            previous.append(u)
            u = nxt
            active = [i for i in active if u not in data[i][0]]
        groups = {}
        for i in active:
            key = data[i][2].intersection(subsets(u))
            groups.setdefault(key, []).append(i)
        if len(groups) > 2:
            assert all(any(not (other <= r) for other in groups) for r in groups)
            verify_three(root, data, cases)
            counts["three_groups"] += 1
            continue
        if not groups:
            d, h = 1, {1: u}
        else:
            # A further step is impossible. Each group has a common witness,
            # and in the two-group case every such witness is settled.
            assert len(groups) == 2
            found = []
            for g in groups.values():
                w = next(v for v in subsets(u)
                         if all(v in data[i][0] - data[i][1] for i in g))
                assert all(w in p or w in r for p, _, r in data)
                found.append(w)
            d, h = 3, {1: found[0], 2: found[1], 3: u}
        while previous:
            new = d + 1
            h = {v: h[(v & d) | (1 if v & new else 0)]
                 for v in subsets(d | new) if v != d | new}
            d |= new
            h[d] = previous.pop()
        assert size(d) <= 4 and h[d] == root
        assert all(not h[v] & ~h[w] for w in h for v in subsets(w))
        verify_witnesses(h, data)
        counts["recovered"] += 1
    print('last three groups:', cases)
    return counts


if __name__ == "__main__":
    assert len(persistent(7)) == 19
    print("one implication:", check_one())
    print("two indices and marker translation:", check_two())
    check_sharp()
    print("four-endpoint lower bound and example: OK")
    check_intersections()
    print("intersecting supports, 31 points after duplication and marker translation: OK")
    check_tables()
    print("three requirements and restored roots:", check_residual())
    print("lower-bound models, points before/after adding markers:",
          [check_lower_bound(d) for d in (1, 2)])
