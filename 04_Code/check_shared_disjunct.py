"""Regression checks for Sections 2 and 8 of One shared disjunct.

Run with Python 3.10+ and assertions enabled. Only standard library.
All nonempty subsets are considered in each simplex computation.
The checks exercise the constructions, not the general theorems.
"""
from functools import lru_cache
from itertools import combinations
from random import Random

R = Random(27122026)


def subsets(s):
    for k in range(len(s) + 1):
        for t in combinations(sorted(s), k):
            yield frozenset(t)


@lru_cache(None)
def simplex(n):
    size = 1 << n
    one = (1 << size) - 2
    masks = []
    for b in range(n):
        masks.append(sum(1 << j for j in range(size) if (j >> b) & 1))

    def down(x):
        for b in range(n):
            x |= (x & masks[b]) >> (1 << b)
        return x & one

    def arrow(x, y):
        bad = x & ~y
        for b in range(n):
            bad |= (bad << (1 << b)) & masks[b]
        return one & ~bad

    return one, down, arrow


def random_term(height):
    if height == 0 or R.random() < 0.18:
        return R.choice("pq01")
    return (R.choice("&>|>"), random_term(height-1), random_term(height-1))


def translate(n, value, term):
    root, one, imp = (1 << n)-1, *simplex(n)[::2]
    x = dict(value, **{"0": 0, "1": one})
    joins = []

    def visit(f):
        if f not in x:
            op, a, b = f
            i, j = visit(a), visit(b)
            if op == "|":
                joins.append((a, b, f))
            x[f] = {"&": i & j, "|": i | j, ">": imp(i, j)}[op]
        return x[f]

    answer = visit(term)
    if len(joins) > 4:
        return None
    if not joins:
        joins.append(("1", "1", "1"))
    m = len(joins)
    full, down, arrow = simplex(n + m + 2)
    a, z = 1 << n, 2 << n
    slots = [4 << (n + i) for i in range(m)]
    s = t = 0
    for w in range(1, 1 << (n + m + 2)):
        k = w & root
        live = [j for j, bit in enumerate(slots) if w & bit]
        if not w & a or not live or (not w & z and (
            not k or all((1 << k) & x[joins[j][0]] for j in live)
        )):
            s |= 1 << w
        if not k or not w & z or len(live) != m or (1 << k) & answer:
            t |= 1 << w
    assert down(s) == s and down(t) == t

    def box(u):
        return s | arrow(s, u)

    def g(mask):
        return down(1 << mask)

    def named(f):
        return box(arrow(one, x[f]))

    tables = arrow(x["1"], full) & arrow(full, x["1"]) & arrow(x["0"], 0)
    for f in x:
        if isinstance(f, tuple):
            op, b, c = f
            if op == "|":
                tables &= arrow(x[b], x[f]) & arrow(x[c], x[f])
            else:
                rhs = x[b] & x[c] if op == "&" else arrow(x[b], x[c])
                tables &= arrow(x[f], rhs) & arrow(rhs, x[f])
    beta = box(t)
    delta = arrow(box(0), s) & arrow(box(g(root)), s)
    delta &= box(arrow(g(root), tables)) & arrow(named(term), beta)
    for (b, c, d), i in zip(joins, slots):
        h = box(g(root | a | i))
        k = box(g(root | a | z | i))
        v = arrow(box(g(a | z | i)), s)
        delta &= arrow(h & named(d), named(c))
        delta &= arrow(k & arrow(h, s), named(b)) & arrow(v, beta)
    assert delta == full, (n, value, term)
    assert (arrow(delta, beta) == full) == (answer == one)
    return len(joins)


def check_marks(flag):
    # Upper poset by principal upsets. I has two colours, J has two.
    P = {0: {0}, 1: {1}, 2: {2, 0}, 3: {3, 0, 1},
         4: {4}, 5: {5}, 6: {6, 4, 5}, 7: {7, 2, 0, 4},
         8: {8, 3, 0, 1, 4}, 9: {9, 7, 8, 0, 1, 2, 3, 4, 5}}
    I, J = {0, 1}, {4, 5}
    pure = {p for p in P if P[p].isdisjoint(J)}
    F = [f for f in subsets(pure) if all(P[p] <= f for p in f)]
    Y = set(range(1, len(F)))
    if flag:
        # Optional extra least point with the same pure information.
        F.append(F[-1])
        Y.add(len(F)-1)
    root = len(F)-1
    Q = {r: {t for t in range(len(F)) if F[t] <= F[r] and t <= r}
         for r in range(len(F))}
    K = {r: {p for p in P if P[p] & pure <= F[r]} for r in Q}
    if flag:
        K[root-1].remove(9)
    for r in Q:
        for p in K[r]:
            assert P[p] <= K[r]
            assert any(p in K[d] and F[d] == P[p] & pure for d in Q[r])
    assert all(K[t] <= K[r] for r in Q for t in Q[r])

    des = {frozenset(Q[r] - {0}): r for r in Y}
    for r in Y:
        des[frozenset([r])] = R.choice(sorted(
            t for t in Q[r] - {0} if len(Q[t]) == 2))
    teams = list(subsets(Y))
    L = {b: {0}.union(*(Q[r] for d, r in des.items() if d <= b)) for b in teams}
    LH = {b: set().union(*(K[r] for r in L[b])) for b in teams}
    marks = {}
    colour = {}

    def mark(d, p):
        d = frozenset(d)
        assert d and marks.setdefault(d, p) == p

    for d, r in des.items():
        for p in pure:
            if F[r] == P[p]:
                mark(d, p)
        if len(d) == 1:
            colour[next(iter(d))] = marks[d]
    C = {100 + j for j in J}
    for c in C:
        colour[c] = c-100
    extra = set()

    def node(b, p):
        d = R.choice([a for a in teams if a <= b and p in LH[a]
                      and LH[a] & pure == P[p] & pure])
        v = 200+len(extra)
        extra.add(v)
        colour[v] = R.choice(sorted(P[p] & J))
        block = {v}
        for p1 in P[p] - {p} - pure - J:
            block.update(node(d, p1))
        mark(d | block | {c for c in C if colour[c] in P[p]}, p)
        return block

    for b in teams:
        for p in LH[b] - pure - J:
            node(b, p)
    for v, c in colour.items():
        mark({v}, c)
    fixed = extra | C
    # Direct verification of (i)--(iii); teams missing a fixed vertex
    # are inactive and cannot contain any active team.
    assert L[frozenset(Y)] == Q[root]
    for a in teams:
        assert all(L[b] <= L[a] for b in teams if b <= a)
        for r in L[a]:
            assert any(L[b] == Q[r] for b in teams if b <= a)
        assert {p for d, p in marks.items() if d <= a | fixed} == LH[a]
    for d, p in marks.items():
        assert {v for e, v in marks.items() if e <= d} == P[p]
    return len(teams), len(marks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    counts = [0]*5
    for n in range(1, 5):
        one, down, _ = simplex(n)
        for _ in range(320):
            val = {p: down(R.getrandbits(one.bit_length())) for p in "pq"}
            x = translate(n, val, random_term(R.randint(1, 5)))
            if x is not None:
                counts[x] += 1
    print("Translation tests by slot count 1 to 4:", counts[1:], "total", sum(counts))
    print("Active teams and marks:", [check_marks(i % 2) for i in range(10)])
