"""Finite check for multiplicative-input.tex. Run with Python 3 + NumPy.

For a finite test, set the base input A_1(h,k) = h. This is deliberately
NOT an ML theorem. We check the decoding and countervaluation identities,
not existence of a separation. Two normalized 2-chains take the place of
the (possibly infinite) Z1,Z2. The resulting product has 884735 actual
points. Every displayed implication is evaluated on its entire cone.
"""
import numpy as np

# Three factors D(Z_i) consist of one two-chain and four singleton
# factors. The last value of each axis is the absence state. The
# artificial all-absent greatest point forces even falsum.
dims = (3, 2, 2, 2, 2) * 3 + (4, 2)
bot = np.zeros(dims, dtype=bool)
bot.flat[-1] = True
top = np.ones(dims, dtype=bool)
checks = []


def imp(a, b):
    bad = np.asarray(a & ~b)
    if bad.shape != dims:
        bad = np.broadcast_to(bad, dims).copy()
    for i, d in enumerate(dims):
        z = np.moveaxis(bad, i, 0)
        for j in range(d - 2, -1, -1):
            np.logical_or(z[j], z[j+1], out=z[j])
    return ~bad


def neg(a, b=bot):
    return imp(a, b)


def dn(a, b=bot):
    return neg(neg(a, b), b)


def check(name, actual, expected):
    diff = np.broadcast_to(actual ^ expected, dims)
    if diff.any():
        i = np.unravel_index(diff.argmax(), dims)
        raise AssertionError((name, tuple(map(int, i))))
    checks.append(name)


axes = [np.arange(d).reshape((1,)*i+(d,)+(1,)*(len(dims)-1-i))
        for i, d in enumerate(dims)]
zero = tuple(0 for _ in dims)
absent = [a == d-1 for a, d in zip(axes, dims)]


def factor(start, second=False):
    a, delta, b1, b2, c = axes[start:start+5]
    h = a > 0
    k = h if second else a == 2
    first_abs = (a == 2) & (delta == 1)
    empty = first_abs & (b1 == 1) & (b2 == 1) & (c == 1)
    root = (a == 0) & (delta == 0) & ((b1+b2+c) == 0)
    x = ((c == 1) & (
        first_abs | (((b1 + b2) == 2) & ((a != 0) | (delta == 1))) |
        (((b1 + b2) == 1) & (delta == 1) & h) |
        (((b1 + b2) == 0) & (delta == 1) & k)
    )) | ((c == 0) & first_abs & (b1+b2 >= 1))
    y = first_abs & ((b1+b2) == 2)
    return x, y, root, empty, c == 0


px, py, pr, pa, p11 = factor(0)
nx, ny, nr, na, n11 = factor(5)
hx, hy, hr, ha, h11 = factor(10, True)
d, l = axes[-2:]
dx, dy, da, la = d >= 2, d >= 1, d == 3, l == 1
xa, ya = pa & na & da, ha & la
# Swap the two raw values on P.
anomaly = (~ha & ~na) | (h11 & ~da)
p01 = ~np.logical_and.reduce([np.broadcast_to(absent[i], dims) for i in range(4)])
x = py & nx & hx & dx & la & ~anomaly
y = px & ny & hy & dy & la & ~anomaly & ~(p01 & ~da)
check("x persistent", imp(top, x), x)
check("y persistent", imp(top, y), y)


def flags(x, y, bottom=bot):
    """T_N,T_H,J_* including relative evaluation when bottom != bot."""
    C, I = dn(y, bottom), neg(y, bottom)
    e = C | I
    d = imp(I, x)
    R, n = e | d, imp(x, e)
    ell, N = imp(n, e), imp(n, R)
    jj = imp(ell, e | x)
    G = imp(d & ell, e | x)
    E, F = G | ell, G | N
    J = imp(imp(N, R), n | R)
    pi = dn(x, bottom) & imp(C, x) & imp(C, y) & imp(ell, R) & J
    W = imp(d & jj, e | x | n)
    A1, A2 = neg(n, R) & W, neg(n, R) & neg(W, R)
    phi = imp(imp(A1, R) | imp(A2, R), R | n | neg(n, R))
    h, k = E | imp(G, R), E | R
    LB = imp(dn(h, E), imp(dn(k, E), k))
    common = pi & phi & imp(h, F)  # A_1(h,k)=h for this finite trial
    return imp(common & LB, F), imp(common & imp(LB, F), F), imp(pi, phi)


TN, TH, Delta = flags(x, y)
TP = flags(y, x)[0]
check("N", TN, ~nr)
check("H", TH, ~hr)
check("P", TP, ~pr)

g11 = dn(x & y)
gpos, gneg, m = dn(y), dn(x), dn(x | y)
f, g = imp(g11, y), imp(g11, x)
up, jp = imp(gpos, y), Delta
K, BN = TN | g, TN | f
U, V = TP & BN & (K | up), TH | m
s = U & V & (TN | (jp & m)) & (TH | (jp & f & up))
snf = (TP & TN & TH) | (TP & jp & m & up) | (TP & jp & m & TH & f & g)
check("three multiplicative disjuncts", snf, s)
check("s persistent", imp(top, s), s)
check("s dense", dn(s), top)
C, W = dn(ya), neg(ya)
check("marker X", C, ya)
check("marker Y", W, xa)
e = C | W
a, dd = imp(C, s), imp(W, s)
E, R, Q = W | dd, e | a, imp(dd, s)
F, D = E | a, imp(a & dd, e | s)
check("a", a, TP & (TN | dy) & (TN | dx | py))
check("d", dd, TH | la)
check("Q on E omissions", E | Q, E | (na & da & px))
check("D negative", R | ~dd | ~nr | ~D, top)
# The following calculation also includes the old chain top and every
# single retained H-vertex. Sum of deficits is one precisely at terminals.
yt = sum(dim-1-ax for dim, ax in zip(dims[10:15]+(2,), axes[10:15]+[l])) == 1
check("D positive", R | ~dd | nr | ~yt | D, top)
j = imp(dn(D, R), R | D)
L, M = imp(dd, dn(D, R)), imp(dd, neg(D, R))
G = imp(L, F) | imp(neg(Q, E), F)
phi = dn(s) & imp(dd, imp(j, D | neg(D, R))) & dn(L | M, F)
root_only = np.ones(dims, dtype=bool)
root_only[zero] = False
check("Phi", phi, top)
check("G", G, root_only)

# Calculate B_E and its inner translated A directly on this same grid.
b, q = E | a, E | Q
I, J = neg(q, E), dn(q, E)
h = imp(I, b)
Ep = I | h
Fp = Ep | imp(J, b)
check("E prime", Ep, E | pa | ~nr | (d != 0))
check("F prime", Fp, root_only)
u, v = Ep | imp(J, q), Ep | imp(h, b)
check("u on the retained copy", u, Ep | px)
check("v on the retained copy", v, Ep | py)
As = flags(u, v, Ep)[0]
check("translated A", As, root_only)
BE = imp(imp(As, Fp), Fp)
check("translated B", BE, root_only)
OB = imp(phi & imp(BE, G), G)
check("outer observation", OB, root_only)
print(f"{len(checks)} checks passed on {bot.size-1:,} points")
print("No ML separator is assumed in this finite test. Base input A_1 = h.")
