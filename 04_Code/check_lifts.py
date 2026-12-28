"""Finite checks for the two three-colour constructions in competing-lifts.pdf."""
from itertools import product

def subsets(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0

def bits(x):
    return tuple(bool(x & (1 << i)) for i in range(4))

def projections(x):
    a,b,c,t = bits(x)
    return b or (t and a), c or (t and b), a or (t and c)

def positive(x):
    a,b,c,_ = bits(x)
    return b and c, a and c, a and b

def cube(x,y,M):
    # a,b,c change when colours 2,3,1 enter M.
    u = x | (y & (((M >> 1) | (M << 2)) & 7))
    if not ((x ^ y) & 8):
        return u
    for i in range(3):
        if x & (1 << ((i + 1) % 3)) or not y & (1 << i):
            return u | (8 if M & (1 << i) else 0)
    assert (x,y) == (0,15)
    return u | (8 if M == 7 else 0)

def check_cubes():
    count = 0
    for y in range(16):
        for x in subsets(y):
            count += 1
            assert cube(x,y,0) == x and cube(x,y,7) == y
            for M,i in product(range(8),range(3)):
                u,v = cube(x,y,M), cube(x,y,M | (1 << i))
                assert u & v == u
                assert projections(u)[i] == projections(v)[i]
    print(count, 'intervals passed, including one-point intervals')

def check_fork():
    N = {(s,i):{z for z in range(16) if projections(z|s)[i] != projections(z)[i]}
         for s,i in product([1,2,4,8],range(3))}
    assert [set(i+1 for i in range(3) if not N[s,i])
            for s in [1,2,4,8]] == [{2},{3},{1},set()]
    for i in range(3):
        t,a,c = 8,1<<i,1<<((i+2)%3)
        assert a in N[t,i] and projections(t)[i] == projections(0)[i]
        usable = [j for j in range(3) if j != i
                  and projections(c)[j] == projections(0)[j]
                  and all(projections(s|c)[j] == projections(s)[j]
                          and projections(s|c)[i] == projections(c)[i] for s in (t,a))]
        assert usable == []
    print('All three possible realizing colours of t are excluded')

def check_positive():
    # F-positions (S,b) with S a colour mask. On singleton supports b=0.
    def restrict(v,S):
        if S == 7:
            return (7,v)
        if S.bit_count() == 2:
            return (S,int(positive(v)[(7 ^ S).bit_length()-1]))
        return (S,0)
    labels = {restrict(v,S) for v,S in product(range(8),range(1,8))}
    def above(x,y):
        S,v = x
        T,w = y
        if S & T != T:
            return False
        if S == 7:
            return restrict(v,T)[1] & w == restrict(v,T)[1]
        return T != S or v <= w
    def h(A):
        S = (A & 7) | (A >> 3)
        v = (7 ^ ((A & 7) & (A >> 3))) & S
        return restrict(v,S)
    assert len(labels) == 17
    for A in range(1,64):
        assert {h(B) for B in subsets(A) if B} == {y for y in labels if above(h(A),y)}
    print('All 63 cones of the six-vertex simplex passed')

if __name__ == '__main__':
    check_cubes()
    check_fork()
    check_positive()
