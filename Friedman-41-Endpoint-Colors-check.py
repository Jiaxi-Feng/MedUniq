"""Finite checks for Endpoint Colors and Fixed Substitutions. No TeX or external libraries."""
from itertools import product
from functools import lru_cache


@lru_cache(None)
def subsets(u):
    result = []
    v = u
    while v:
        result.append(v)
        v = (v - 1) & u
    return tuple(result)


@lru_cache(None)
def downsets(nodes):
    if not nodes:
        return (frozenset(),)
    u = nodes[-1]
    rest = downsets(nodes[:-1])
    below = set(subsets(u)).intersection(nodes) - {u}
    return rest + tuple(x | {u} for x in rest if below <= x)


def subsets_with_colors(sizes):
    groups = []
    for size in sizes:
        groups.append(((1 << size) - 1) << sum(sizes[:len(groups)]))
    return tuple(u for u in reversed(subsets(sum(groups))) if all(u & g for g in groups))


NEXT = dict(zip("01dab", map(frozenset, ("0", "1", "d1", "a01", "bad01"))))


def classify(nodes, a):
    result = {}
    for u in nodes:
        above = [result[v] for v in subsets(u) if v in result]
        if u in a:
            kind = "1"
        elif not any(k in "1dab" for k in above):
            kind = "0"
        elif "0" not in above:
            kind = "d"
        elif "d" not in above:
            kind = "a"
        else:
            kind = "b"
        assert frozenset(above + [kind]) == NEXT[kind]
        result[u] = kind
    return result


def test_kinds():
    count = 0
    for sizes in [(1,), (2,), (3,), (4,), (1, 1), (1, 2), (1, 3), (2, 2),
                  (2, 3), (1, 1, 2), (1, 2, 2), (1, 1, 1, 3)]:
        nodes = subsets_with_colors(sizes)
        kinds = set()
        for a in downsets(nodes):
            result = classify(nodes, a)
            root = nodes[-1]
            kinds.add(result[root])
            e = {u for u in nodes if all(v in a for v in nodes
                                       if v & u == v and result[v] == "0")}
            # E is relative double negation. A negative successor never belongs to a.
            assert e == {u for u in nodes if result[u] in ("1", "d")}
            failure = root not in e and bool(e - a)
            assert failure == (result[root] == "b")
            if failure:
                assert sum(sizes) >= len(sizes) + 2
            count += 1
        if max(sizes) >= 3:
            assert kinds == set(NEXT)
    return count


def test_star():
    count = 0
    for m in (1, 2, 3, 4):
        center = (1 << m) - 1
        nodes = tuple(reversed(subsets(center)))
        leaves = [1 << m, 2 << m]
        edges = [center | l for l in leaves]
        universe = center | sum(leaves)
        full = [u for u in subsets(universe) if u & center and all(u & l for l in leaves)]
        for a, b in product(downsets(nodes), repeat=2):
            # The sample input formula is (p1 -> p2) or (p2 -> p1).
            def formula(u):
                return (not any(v in a - b for v in subsets(u)) or
                        not any(v in b - a for v in subsets(u)))
            def certificate(u):
                return u in a or u in b or formula(u)
            def r(u):
                if not u & center:
                    return u in leaves
                if u & center == u:
                    return certificate(u)
                return any((u | edge) == edge and (u & center) in vals
                           for edge, vals in zip(edges, (a, b)))
            def test(u, j):
                return (u | edges[j]) == edges[j] and (
                    not u & center or not u & leaves[j] or r(u))
            for u in full:
                values = [all(test(v, j) for v in subsets(u & edge)) for j, edge in enumerate(edges)]
                assert values == [(u & center) in a, (u & center) in b]
                assert {v & center for v in full if v & u == v} == set(subsets(u & center))
                assert all(r(v) for v in subsets(u & center)) == certificate(u & center)
                if not certificate(u & center):
                    assert not formula(u & center) and not any(values)
            count += 1
    # In every persistent valuation on the five endpoints, pin both wings
    # to singletons and check the reverse construction, without assuming
    # the canonical form of r used in the forward direction.
    for sizes in ((1, 2, 2), (2, 1, 2), (2, 2, 1), (3, 1, 1)):
        a, b, c = sizes
        x = (1 << a) - 1
        y = ((1 << b) - 1) << a
        z = ((1 << c) - 1) << (a + b)
        nodes = tuple(reversed(subsets(x | y | z)))
        for truth in downsets(nodes):
            if x in truth:
                continue
            for i in [u for u in subsets(y) if u & (u - 1) == 0]:
                for j in [u for u in subsets(z) if u & (u - 1) == 0]:
                    keep = x | i | j
                    assert keep & x not in truth
                    assert x | i not in truth and x | j not in truth
                    for edge in (i, j):
                        values = {v for v in subsets(x) if (v | edge) in truth}
                        assert all(set(subsets(v)) <= values for v in values)
                    count += 1
    return count


def test_ladder():
    # For each n verify the Rieger--Nishimura recursion on all integer nodes at once.
    for n in [1, 2, 3, 5, 16, 256]:
        top = 2 * n + 2
        points = range(1, top + 1)
        mask = (1 << top) - 1
        def point(i):
            return 1 << (i - 1)
        def imply(a, b):
            bad = a & ~b
            if not bad:
                return mask
            if bad & point(top):
                return 0
            # A point accesses every integer at least two places to its left and itself.
            least = (bad & -bad).bit_length()
            return mask & ~bad & (((1 << (least + 1)) - 1) | point(top))
        p, q = point(1) | point(top), point(top)
        a, b = imply(p, q), p | q
        for j in range(1, 2 * n + 1):
            assert b == ((1 << j) - 1) | q
            assert a == ((1 << (j - 1)) - 1) | point(j + 1) | q
            a, b = imply(a, b), a | b
        if n > 5:
            continue
        def up(i):
            return {j for j in points if i == j or j == top or (i != top and i >= j + 2)}
        root = top - 1
        mids = sorted(up(root) - {root, top})
        def f(u):
            holes = [i for bit, i in enumerate(mids, 2) if not u & (1 << bit)]
            if u & 3 != 3 or any(i + 1 in holes for i in holes):
                return top
            return min([root] + holes)
        for u in subsets((1 << root) - 1):
            assert {f(v) for v in subsets(u)} == up(f(u))


if __name__ == "__main__":
    print("Color sets and valuations:", test_kinds())
    print("Two pairs and their intersection:", test_star())
    test_ladder()
    print("Ladder and successor checks passed.")
