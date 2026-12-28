"""Finite checks for shared-indices.tex. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations, product
from functools import reduce
from operator import xor


def parts(s, empty=False):
    return tuple(frozenset(c) for k in range(int(not empty), len(s)+1)
                 for c in combinations(s, k))


def boxes(sides):
    return tuple(product(*(parts(x) for x in sides)))


def image(f, box):
    return frozenset(f[x] for x in product(*box))


def counts(upper, E, obs):
    return {a: tuple(max(len(E[b]) for b in succ
                         if len({theta(z) for z in E[b]}) == 1)
                     for theta in obs) for a, succ in upper.items()}


def test(upper, E, root, obs, sides, f, positive=False):
    """Return True exactly if the specified array passes the two-sided test."""
    U = boxes(sides)
    assert set(f) == set(product(*sides))
    assert set(f.values()) == E[root]
    for x, y in combinations(E[root], 2):
        assert sum(h(x) == h(y) for h in obs) < 2
    for x, y in combinations(f, 2):
        diff = [j for j in range(len(x)) if x[j] != y[j]]
        if len(diff) == 1:
            assert [j for j, h in enumerate(obs) if h(f[x]) == h(f[y])] == diff
    n = counts(upper, E, obs)
    sizes = {B: tuple(map(len, B)) for B in U}
    below = {B: [A for A in U if all(a <= b for a, b in zip(A,B))] for B in U}
    im = {B: image(f, B) for B in U}
    good = {(a, B) for a, B in product(upper, U) if E[a] == im[B]}
    while True:
        tmp = {(a, B) for a, B in good
               if all(any((b,C) in good for b in upper[a]) for C in below[B])
               and all(any((b,C) in good for C in below[B]) for b in upper[a])}
        if tmp == good:
            break
        good = tmp
    # The count identity is checked AFTER unpruned iteration.
    assert all(n[a] == sizes[B] for a, B in good)
    if positive:
        assert all(any((a,B) in good for B in U) for a in upper)
        assert all(any((a,B) in good for a in upper) for B in U)
    return (root, sides) in good


def code_order(Z):
    """Verify the orders and the two local properties in the triangle example."""
    D = frozenset(range(3))
    def project(a, S):
        if len(S) == 1:
            return (S, frozenset([0]))
        if a[0] == S:
            return a
        i, = D-S
        return (S, frozenset((x >> i) & 1 for x in a[1]))
    F = [(S, A) for S in parts(D) for A in parts(project((D,Z), S)[1])]
    def le(a,b):
        return b[0] <= a[0] and b[1] <= project(a,b[0])[1]
    def lift(a,b):
        return [u for u in F if le(a,u) and u[0] == a[0] and
                project(u,b[0]) == b and
                project(u,a[0]-b[0]) == project(a,a[0]-b[0])]
    for a,b in product(F,repeat=2):
        if not le(a,b):
            continue
        assert le(a,project(a,b[0])) and le(project(a,b[0]),b)
        if b[0] != a[0]:
            assert lift(a,b)
        if b[0] == D:
            w = next(iter(b[1]))
            axis = {v: next(i for i in D if not ((v ^ w) >> i) & 1)
                    for v in a[1]-b[1]}
            C = {I:(D,a[1]-{v for v in axis if axis[v] in I}) for I in parts(D,True)}
            assert C[frozenset()] == a and C[D] == b
            for I,x in C.items():
                for j in D-I:
                    y = C[I | {j}]
                    assert le(x,y) and project(x,D-{j}) == project(y,D-{j})
    return len(F)


def triangle():
    C = frozenset([0, 3, 5, 6])
    report = Counter()
    obs = [(lambda z,i=i:(z >> i) & 1) for i in range(3)]
    for Z in parts(C):
        m = code_order(Z)
        E = {A:A for A in parts(Z)}
        upper = {A:parts(A) for A in E}
        valid = False
        # Enumerate all normalized sums in the even code.
        for z in Z:
            for dirs in parts(range(3), True):
                sides = tuple(frozenset([0, 7 ^ (1<<i)]) if i in dirs
                              else frozenset([0]) for i in range(3))
                f = {x:reduce(xor, x, z) for x in product(*sides)}
                if set(f.values()) == Z:
                    valid |= test(upper,E,Z,obs,sides,f)
        assert valid == (len(Z) <= 2)
        assert len(Z) != 3 or m == 19
        report[(len(Z), m, valid)] += 1
    print("Triangle (words, points, passes):", sorted(report.items()))


def positive_case(name,sides,f,obs):
    """Test the full order of box images, with an extra six-point order below each image."""
    B = boxes(sides)
    V = {image(f,A) for A in B}
    W = {v: {image(f,A) for A in B if all(a <= b for a,b in zip(A,X))}
         for X in B for v in [image(f,X)]}
    for X in B:
        assert W[image(f,X)] == {image(f,A) for A in boxes(X)}
    Q = range(6)
    def le(i,j):
        return i == j or i == 0 or j == 5 or (i in [1,2] and j in [3,4])
    K = tuple(product(V,Q))
    upper = {(v,i):{(w,j) for w,j in K if w in W[v] and le(i,j)} for v,i in K}
    r = (image(f,sides),0)
    E = {a:a[0] for a in K}
    assert test(upper,E,r,obs,sides,f,True)
    # A concrete full cover. First input is inert, so it can also carry Q.
    # Check every position, all successors, and every opposite observation.
    def cover(A):
        missing = set(Q)-A
        if missing & {0,5} or {1,2} <= missing or {3,4} <= missing:
            return 5
        return max(missing,default=0)
    states = {(A,X):(image(f,X),cover(A)) for A,X in product(parts(Q),B)}
    assert states[(frozenset(Q),sides)] == r
    opposite = {}
    for (A,X), a in states.items():
        assert {states[(T,Z)] for T,Z in product(parts(A),boxes(X))} == upper[a]
        for j,h in enumerate(obs):
            key = (j, A if j else None, X[:j]+X[j+1:])
            v = frozenset(map(h,E[a]))
            assert opposite.setdefault(key,v) == v
    print(name, "outputs",len(E[r]),
          "full points",len(K),"tested full cones",len(states))


def positives():
    for m,n in [(2,2),(2,3),(3,3)]:
        U = tuple(map(frozenset,(range(1),range(m),range(n))))
        f = {x:x[1:] for x in product(*U)}
        positive_case("Rectangle", U,f,[lambda x:x,lambda x:x[1],lambda x:x[0]])
    # A nonlinear array with opposite corners identified. Any two opposite
    # observations identify its outcome, but its joint map is not injective.
    U = tuple(map(frozenset,(range(1),range(2),range(2),range(2))))
    f = {x:(0,0,0) if all(x[1:]) else x[1:] for x in product(*U)}
    def drop(j,z):
        x,y = z[:j]+z[j+1:]
        return x-y
    positive_case("Collapsed corners", U,f,[lambda x:x]+
                  [lambda z,j=j:drop(j,z) for j in range(3)])


if __name__ == "__main__":
    triangle()
    positives()
