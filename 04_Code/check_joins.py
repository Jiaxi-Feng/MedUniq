"""Exhaustive finite checks for full-joins.pdf. Python 3.10+, standard library."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter


def bits(v):
    while v:
        bit = v & -v
        yield bit.bit_length() - 1
        v -= bit


def rooted_orders(n):
    # Enumerate all partial orders on 0,...,n-1 with root 0
    # in which the numerical numbering is a linear extension.
    up = [0] * n
    up[0] = (1 << n) - 1
    def go(i):
        if i == 0:
            yield tuple(up)
            return
        for sub in range(1 << (n-i-1)):
            w = sub << (i+1)
            if all(up[j] & ~w == 0 for j in bits(w)):
                up[i] = w | (1 << i)
                yield from go(i-1)
    yield from go(n-1)


def flag_order(d, regions):
    # A flag is visible on a support iff its entire region is retained.
    pts = [(s, w) for s in range(1, 1 << d)
           for w in range(1 << len(regions))
           if all(regions[k] & ~s == 0 for k in bits(w))]
    pts.sort(key=lambda a: (-a[0].bit_count(), a[1]))
    visible = lambda s: sum(1 << k for k, R in enumerate(regions)
                            if R & ~s == 0)
    # On a singleton, visible flags may still change. Its greatest
    # point is the actual terminal of that colour.
    return tuple(sum(1 << j for j,(t,v) in enumerate(pts)
                     if t & ~s == 0 and (w & visible(t)) & ~v == 0)
                 for s,w in pts)


def least(up, mask):
    if mask:
        first = (mask & -mask).bit_length() - 1
        if not mask & ~up[first]:
            return first
    return None


def run(up, report, check_markers=True):
    n = len(up)
    term = [j for j,u in enumerate(up) if u == 1 << j]
    d = len(term)
    D = (1 << d) - 1
    support = [sum(1 << i for i,t in enumerate(term) if u & (1 << t))
               for u in up]
    full = [x for x,s in enumerate(support) if s == D]
    res = {}
    for x in range(n):
        for s in range(1, D+1):
            if support[x] & s:
                m = sum(1 << y for y in bits(up[x]) if support[y] & ~s == 0)
                a = least(up, m)
                if a is None or support[a] != support[x] & s:
                    return 'restriction'
                res[x,s] = a
        res[x,0] = None
    for x in full:
        for s in range(1, D+1):
            required = {y for y in bits(up[res[x,s]]) if support[y] == s}
            seen = {res[y,s] for y in full if up[x] & (1 << y)}
            if not required <= seen:
                return 'advance'
    join = {}
    for x,y in product(full, repeat=2):
        j = least(up, up[x] & up[y])
        if j is None:
            return 'join'
        assert j in full
        join[x,y] = j
    irreducibles = [x for x in full if x and not any(
        join[u,v] == x for u,v in combinations([a for a in full if a < x], 2))]
    m = len(irreducibles)
    def cube(t):
        q = {0:0, D:t}
        def search(S):
            if S > D:
                return q.copy()
            for a in ([t] if S == D else full):
                if not (up[a] & (1 << t)):
                    continue
                ok = True
                for i in bits(S):
                    b = q[S ^ (1 << i)]
                    if not up[b] & (1 << a) or res[b,D^(1<<i)] != res[a,D^(1<<i)]:
                        ok = False
                        break
                if ok:
                    q[S] = a
                    ans = search(S+1)
                    if ans is not None:
                        return ans
            return None
        return search(1)
    cubes = [cube(t) for t in irreducibles]
    if any(c is None for c in cubes):
        return 'cube'
    def test(markers):
        width = m + int(markers)
        if not width:
            return False
        N = d * width
        labels = [None] * (1 << N)
        cones = [0] * (1 << N)
        @lru_cache(None)
        def read(A):
            x = 0
            for j,c in enumerate(cubes):
                x = join[x, c[A[j]]]
            return x
        for B in range(1, 1 << N):
            A = [0] * m
            s = 0
            for i in range(d):
                part = (B >> (width*i)) & ((1 << width)-1)
                if part:
                    s |= 1 << i
                    for j in range(m):
                        if (markers and not part & (1 << m)) or not part & (1 << j):
                            A[j] |= 1 << i
            a = res[read(tuple(A)),s]
            labels[B] = a
            assert support[a] == s
            cones[B] = 1 << a
            for j in bits(B):
                cones[B] |= cones[B ^ (1 << j)]
            if cones[B] != up[a]:
                return False
        if markers:
            report['teams'] += (1 << N) - 1
            report['largest simplex'] = max(report['largest simplex'], N)
        return labels[-1] == 0
    assert test(True), (up, res, irreducibles, cubes)
    if check_markers and m and not test(False):
        report['fails without markers'] += 1
    return 'covered'


if __name__ == '__main__':
    total, details = Counter(), Counter()
    for n in range(1,8):
        for up in rooted_orders(n):
            total[run(up,details)] += 1
    print('Numbered frames through 7 points:', sum(total.values()), dict(total))
    print('Covers verified:', dict(details))
    extra = Counter()
    for d, regions in [(2,(1,2,3,3,3)), (3,(3,5,6,7)), (4,(7,11,13))]:
        frame = flag_order(d, regions)
        assert run(frame, extra, False) == 'covered'
        print('Flags', d, regions, 'frame size', len(frame))
    print('Additional finite checks:', dict(extra))
