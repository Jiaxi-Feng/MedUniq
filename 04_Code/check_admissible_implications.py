"""Finite consistency checks for admissible-implications.tex. Plain Python 3.10+.
The unbounded theorems in the paper use mathematical proofs, not these tests.
"""
from itertools import combinations, product
from fractions import Fraction

def directions(n, edges):
    cones = [{i} for i in range(n)]
    for i,j in edges:
        cones[i].add(j)
    for k in range(n):
        for i in range(n):
            if k in cones[i]:
                cones[i].update(cones[k])
    return list(map(frozenset,cones))

def sublists(n):
    for m in range(1 << n):
        yield frozenset(i for i in range(n) if m & (1 << i))

def upset_list(P):
    return [U for U in sublists(len(P)) if all(P[i] <= U for i in U)]

def imp(P,A,B):
    return frozenset(i for i,c in enumerate(P) if not c & (A-B))

def check_su(P):
    # For any failure of (A -> R) or (B -> S), enlarge R,S to omit
    # only predecessors of the chosen witnesses. This preserves a true premise.
    U = upset_list(P)
    whole = frozenset(range(len(P)))
    D = [frozenset(i for i,C in enumerate(P) if t not in C) for t in whole]
    for A,B in product(U,repeat=2):
        V = imp(P,imp(P,A,set()),B) & imp(P,imp(P,B,set()),A)
        for a,b in product(A,B):
            assert imp(P,V,D[a]|D[b]) <= D[a]|D[b]
    return len(U)

def check_prefix(P):
    U = upset_list(P)
    for b,u in product(U,repeat=2):
        c = u | imp(P,u,b)
        assert b <= c and imp(P,c,b)==b
        for i,S in enumerate(P):
            assert i in c or S & (c-b)
    return len(U)**2

def nine():
    # r s u v z z1 z2 a b
    P = directions(9, [(0,1),(0,4),(1,2),(1,3),(4,5),(4,6),
                       (5,2),(6,2),(2,7),(2,8),(3,7),(3,8)])
    assert P[3]=={3,7,8}
    for a in (4,5,6):
        assert [i for i,C in enumerate(P) if {3,a} <= C]==[0]
    assert 5 not in P[6] and 6 not in P[5]
    assert 4 not in P[3]
    print("Nine points, SU verified over",check_su(P),"upsets")
    print("Prefix pairs on nine points",check_prefix(P))

def orders(n):
    seen=set()
    edges=list(combinations(range(1,n),2))
    for chosen in sublists(len(edges)):
        P = directions(n,[(0,i) for i in range(1,n)] + [edges[j] for j in chosen])
        if tuple(P) not in seen:
            seen.add(tuple(P))
            yield P

def p_zero(X):
    # Points in X have their own numbers. Append r,w,a,b,i,j,m in that order.
    n=len(X)
    r,w,a,b,i,j,m=range(n,n+7)
    edges=[(r,w),(r,0),(w,a),(w,m),(a,i),(b,j),(m,i),(m,j)]
    for x,S in enumerate(X):
        edges.extend((x,y) for y in S | {b,m})
    P=directions(n+7,edges)
    # The prefixed first coordinate has prefix -1. None denotes deletion.
    Z=[-1,*range(n),None]
    W=[b,j,None]
    def extend(v):
        return Z if v==-1 else ([None] if v is None else [*X[v],None])
    def f(v,t):
        if v is None: return t
        if t is None: return a if v==-1 else i
        if v==-1: return r if t==b else w
        return v if t==b else m
    for v,t in product(Z,W):
        if v is None and t is None: continue
        assert {f(u,k) for u,k in product(extend(v),W[W.index(t):])
                        if u is not None or k is not None} == P[f(v,t)]
    h,d,c={i},{j},{b,j}
    I=imp(P,c,set())
    C=imp(P,I,set())
    E=I|C|imp(P,C,d)
    T=E|imp(P,I,h)
    whole=frozenset(range(n+7))
    assert whole-E==set(range(n))|{r}
    assert whole-T=={r}
    for U in upset_list(X):
        read = E|U|({r} if 0 in U else set())
        out = imp(P,imp(P,read,T),T)
        assert (r in out)==(0 in U)
    return check_prefix(X)

def rectangles():
    # Truth of a mixed implication. Rows list which of m consequent
    # rectangles are met on the first side, columns on the second side.
    tests=0
    for m in range(4):
        S=list(sublists(m))
        full=S[-1]
        for R,C in product(sublists(len(S)),repeat=2):
            one=all(S[i] & S[j] for i,j in product(R,C))
            two=all(all(S[i] & J for i in R) or
                    all(S[j] & (full-J) for j in C) for J in S)
            assert one==two
            tests += 1
    print("Mixed implication tests",tests)

def scores():
    X=[Fraction(i,20) for i in range(21)]
    checked=0
    for a,b,c in product(X,repeat=3):
        if b>max(a,c): continue
        assert b-a<=c
        for e in X:
            if 0<e<c and b-a>c-e:
                assert a<e and b>c-e
                checked+=1
    print("Quantitative inequalities checked",checked)

if __name__=="__main__":
    nine()
    cases=[p_zero(X) for n in range(1,6) for X in orders(n)]
    print("P0 bounded maps and guard readings on",len(cases),"rooted orders")
    print("Additional prefix tests",sum(cases))
    rectangles()
    scores()
