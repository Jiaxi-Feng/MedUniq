"""Check the order maps and the two guards directly on small finite orders."""
from functools import lru_cache
from itertools import combinations, product

import syntax as z


def orders(n):
    """Every rooted poset on 0,...,n-1 whose natural numbering extends its order."""
    pairs = list(combinations(range(1, n), 2))
    for mask in range(1 << len(pairs)):
        up = {i: {i} for i in range(n)}
        up[0] = set(range(n))
        for j, (x, y) in enumerate(pairs):
            if mask >> j & 1:
                up[x].add(y)
        if all(up[y] <= up[x] for x in up for y in up[x]):
            yield up


@lru_cache(None)
def simplex(n):
    def subteams(u):
        t = u
        while t:
            yield t
            t = u & (t - 1)
    return {u: set(subteams(u)) for u in range(1, 1 << n)}


def bounded(X, Y, f):
    assert set(f) == set(X) and set(f.values()) == set(Y)
    for x in X:
        assert {f[t] for t in X[x]} == Y[f[x]], (x, f[x], Y[f[x]])
    return len(X)


def expand(X):
    # D(X) in the proof of the lemma on the four adjoined points.
    new = {'m': {'m', 'i', 'j'}, 'i': {'i'}, 'b': {'b', 'j'}, 'j': {'j'}}
    return new | {x: X[x] | set(new) for x in X}


def extension(X):
    P = expand(X)
    P['a'] = {'a', 'i'}
    P['w'] = {'w', 'm', 'a', 'i', 'j'}
    P['r'] = set(P) | {'r'}
    return P


def product_table(X):
    # A None coordinate is absent, as in the table of the connected product.
    left = {'o': set(X) | {'o', None}, None: {None}}
    left.update({x: X[x] | {None} for x in X})
    right = {'b': {'b', 'j', None}, 'j': {'j', None}, None: {None}}
    P, f = {}, {}
    for l, r in product(left, right):
        if l is r is None:
            continue
        P[l, r] = set(product(left[l], right[r])) - {(None, None)}
        if l == 'o':
            row = {'b': 'r', 'j': 'w', None: 'a'}
        elif l is None:
            row = {'b': 'b', 'j': 'j'}
        else:
            row = {'b': l, 'j': 'm', None: 'i'}
        f[l, r] = row[r]
    return bounded(P, extension(X), f)


def chain(X, L):
    return all(x in X[y] or y in X[x] for x, y in combinations(L, 2))


def columns(X):
    # Ordinary product. Neither the rows nor the columns can become empty.
    n = len(X)
    alpha, beta = 1 << n, 1 << (n + 1)
    full = (1 << (n + 2)) - 1
    M, C = simplex(n + 2), simplex(2)
    P = extension(X)
    f = {}
    for T in M:
        O = full ^ T
        L = {i for i in X if O & (1 << i)}
        if O == 0:
            row = ('a', 'b', 'r')
        elif O == alpha:
            row = ('a', 'j', 'w')
        elif not O & (alpha | beta) and chain(X, L):
            row = ('i', 'b', max(L))
        else:
            row = ('i', 'j', 'm')
        for col, label in enumerate(row, 1):
            f[T, col] = label
    assert set(f.values()) == set(P)
    for (u, c), label in f.items():
        assert {f[t, b] for t in M[u] for b in C[c]} == P[label], (X, u, c, label)
    return len(f)


def cover(X):
    n = len(X) - 1

    def with_top(u):
        L = {0} | {x for x in X if x > 0 and not (u >> (x - 1)) & 1}
        # The last two bits below the star are the two spare vertices.
        if u >> n != 3 or not chain(X, L):
            return 'm'
        return max(L)

    M, f = simplex(n + 3), {}
    star = 1 << (n + 2)
    for u in M:
        if u == star:
            f[u] = 'i'
        elif u > star:
            f[u] = with_top(u - star)
        else:
            f[u] = 'j' if with_top(u) == 'm' else 'b'
    return bounded(M, expand(X), f)


def check_union(P):
    for x in P:
        for y, z in product(P[x], repeat=2):
            assert any(y in P[w] and z in P[w] and all(
                (P[t] & P[y] or t in P[z]) and (P[t] & P[z] or t in P[y])
                for t in P[w]) for w in P[x])


def imp(X, A, B):
    return {x for x in X if not X[x] & (A - B)}


def diagram():
    P = z.D
    nine = {'r': set('rsuvz12ab'), 's': set('suvab'), 'u': set('uab'),
            'v': set('vab'), 'z': set('z12uab'), '1': set('1uab'),
            '2': set('2uab'), 'a': {'a'}, 'b': {'b'}}
    assert {x: nine[x] & set(P) for x in P} == P
    for order in (nine, P):
        check_union(order)
        assert order['v'] == {'v', 'a', 'b'}
        for p in 'z12':
            assert {x for x in order if p in order[x] and 'v' in order[x]} == {'r'}
    # Evaluate the actual diagram formula on the identity map.
    values = {z.bot: set()}
    for p in P:
        values[z.yes[p]] = P[p]
        values[z.no[p]] = {x for x in P if p not in P[x]}
    for i in z.subterms(z.B):
        if i in values:
            continue
        op, a, b = z.DAG[i]
        u, v = values[a], values[b]
        values[i] = u & v if op == '&' else u | v if op == '|' else imp(P, u, v)
    assert values[z.B] == set(P) - {'r'}


def guard_test(X):
    P = extension(X)
    c, d, h = {'b', 'j'}, {'j'}, {'i'}
    I = imp(P, c, set())
    C = imp(P, I, set())
    E = I | C | imp(P, C, d)
    Z = E | imp(P, I, h)
    assert set(P) - E == {'r'} | set(X) and set(P) - Z == {'r'}
    count = 0
    for mask in range(1 << len(X)):
        # Every upset of X omitting x0 is a possible test set here.
        H = {x for x in X if mask >> x & 1}
        if 0 in H or any(not X[x] <= H for x in H):
            continue
        assert 'r' not in imp(P, imp(P, E | H, Z), Z)
        count += 1
    return count


def descent(n):
    M = simplex(n)
    upsets = [set()]
    for i in range(1, 1 << n):
        upsets += [s | {i} for s in upsets if M[i] - {i} <= s]
    count = 0
    # The value of c at singletons determines the partition into I and C.
    for part in range(1 << n):
        I = {t for t in M if not t & part}
        C = {t for t in M if t & part == t}
        for d in upsets:
            E = I | C | imp(M, C, d)
            for h in upsets:
                Z = E | imp(M, I, h)
                for y in set(M) - Z:
                    data, mark = y & ~part, y & part
                    assert data and mark
                    for w in M[mark] - d:
                        if M[w] - d != {w}:
                            continue
                        assert (data | w) not in Z
                        assert M[data | w] - E == {t | w for t in M[data]}
                        count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    diagram()
    samples = [X for n in range(1, 7) for X in orders(n)]
    print('Rooted orders:', len(samples))
    for test in (product_table, cover, columns, guard_test):
        print(test.__name__, sum(test(X) for X in samples))
    print('Minimal witnesses by vertex count:', [(n, descent(n)) for n in range(1, 5)])
