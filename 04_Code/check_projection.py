"""Exhaustive tests of the lifting construction. No external packages."""
from itertools import product
from functools import lru_cache
from collections import Counter


def subsets(s):
    for i in range(s + 1):
        if i & s == i:
            yield i


def check(axes, points, label, le, base, report):
    # The example bases are products of finite chains.
    B = list(product(*[range(a) for a in axes]))
    P = sorted(set(map(base, B)))
    def ble(x,y):
        return all(u <= v for u,v in zip(x,y))
    def least(s):
        return next(x for x in s if all(le(x,y) for y in s))
    def greatest(s):
        return next(x for x in s if all(le(y,x) for y in s))
    f = {p:[x for x in points if label(x) == p] for p in P}
    root = least(points)
    top = {p:greatest(f[p]) for p in P}
    L = {(x,p):least([y for y in f[p] if le(x,y)])
         for x,p in product(points,P) if ble(label(x),p)}
    for x,y in product(points,repeat=2):
        if le(x,y):
            assert ble(label(x),label(y))
            for p in P:
                if ble(label(x),p) and ble(p,label(y)):
                    assert le(L[x,p],y)
    for x in B:
        assert {base(y) for y in B if ble(x,y)} == {p for p in P if ble(base(x),p)}
    J = [(y,t) for y in B for t in f[base(y)] if t != L[root,base(y)]]
    def index_set(s):
        return [j for j in range(len(J)) if s & (1 << j)]
    forced = 0
    @lru_cache(None)
    def u(s):
        nonlocal forced
        if not s:
            return root
        entries = [J[j] for j in index_set(s)]
        y = tuple(map(max,zip(*(w for w,t in entries))))
        p = base(y)
        E = {t for w,t in entries} | {u(k) for k in subsets(s) if k != s}
        for w,t in entries:
            if label(t)==p and all(le(a,t) for a in E):
                return t
        forced += 1
        assert all(le(a,top[p]) for a in E)
        return top[p]

    # The value depends only on (x,S), where S is the common index set.
    # Test every such compressed position and all transitions. Movement
    # to (y,T) with y>=x and T containing S is always realized by adding
    # T to each coordinate. No other transition is possible.
    states = []
    for x in B:
        available = sum(1<<j for j,(w,t) in enumerate(J) if ble(w,x))
        for s in subsets(available):
            states.append((x,s,L[u(s),base(x)]))
    for x,s,a in states:
        assert label(a) == base(x)
        direct = set()
        for y,t,b in states:
            if ble(x,y) and s & t == s:
                direct.add(b)
        assert direct == {v for v in points if le(a,v)}
    assert states[0][2] == root
    report['models'] += 1
    report['common sets'] += len(states)
    report['default choices'] += forced
    report['max indices'] = max(report['max indices'], len(J))


def simple(axes, sizes, report, twist=False):
    B = list(product(*[range(a) for a in axes]))
    points = [(y,i) for y,n in zip(B,sizes) for i in range(n)]
    def le(x,y):
        w,i = x
        z,j = y
        if w != z:
            return all(a<=b for a,b in zip(w,z))
        if sizes[B.index(w)] == 6 and twist:
            return i == j or (i+1)//2 < (j+1)//2
        return i<=j
    check(axes,points,lambda a:a[0],le,lambda x:x,report)


if __name__ == '__main__':
    stats = Counter()
    for sizes in product((1,2,3),repeat=4):
        simple((2,2),sizes,stats)
    for i in range(4):
        simple((2,2),[6 if j==i else 1 for j in range(4)],stats,True)
    for sizes in product((1,2),repeat=8):
        simple((2,2,2),sizes,stats)
    # Genuine cross-fibre dependence, including non-injective base covers.
    for axes in [(2,2),(3,2),(2,3),(3,3)]:
        points = list(product(range(2),repeat=3))
        for cut in range(1,axes[0]):
            for other in range(1,axes[1]):
                base = lambda x:(int(x[0]>=cut),int(x[1]>=other))
                check(axes,points,lambda a:a[:2],
                      lambda x,y:all(a<=b for a,b in zip(x,y)),base,stats)
    print(dict(stats))
