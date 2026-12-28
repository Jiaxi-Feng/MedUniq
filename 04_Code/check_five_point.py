"""Exhaustive finite checks for five-point-test.tex. Standard Python only.

Checks every upward closed suborder, all possible endpoint relations on
at most four masks, and the finite product images in the table proof.
The infinite-frame and substitution claims use the written arguments.
"""
from itertools import product, combinations

def powerset(s):
    s = tuple(s)
    for k in range(len(s)+1):
        yield from (frozenset(t) for t in combinations(s,k))

def algebra(up):
    allsets = [a for a in powerset(up)
               if all(up[x] <= a for x in a)]
    def imp(a,b):
        return frozenset(x for x in up if up[x].isdisjoint(a-b))
    def neg(a):
        return imp(a, frozenset())
    return allsets, imp, neg

def pair(up,x,y):
    _,imp,neg = algebra(up)
    r, i = neg(y), neg(neg(y))
    e = r|i
    j, k = neg(neg(x)), neg(x)
    v, w = imp(imp(x,e),e), imp(i,y)
    return r | (j&v) | (k&w), r

def d_holds(up,p,c):
    _,imp,neg = algebra(up)
    assert neg(neg(c)) == c
    i = neg(c)
    e = i|c
    d = imp(i,p)
    n = imp(p,e)
    ell = imp(n,e)
    return (neg(neg(p)) & imp(c,p) & imp(d&ell, e|p)) == frozenset(up)

bd = {"i":{"i"}, "c":{"c"}, "+":{"+","i","c"},
      "-":{"-","i","c"}, "*":{"*","i"}}
pstar = frozenset({"i","c","+"})
cstar = frozenset({"c"})
assert d_holds(bd,pstar,cstar)
parts,imp,neg = algebra(bd)
i = neg(cstar)
d = imp(i,pstar)
n = imp(pstar,cstar|i)
assert [i&pstar, cstar, pstar, d&n, i] == list(bd.values())
print("The principal definitions are exact.")
for s in parts:
    sub = {x:bd[x] for x in s}
    values = algebra(sub)[0]
    ok = 0
    for x,y in product(values, repeat=2):
        p,c = pair(sub,x,y)
        assert d_holds(sub,p,c)
        ok += ((p,c)==(s&pstar,s&cstar))
    print("suborder", "".join(sorted(s)) or "empty", "lifts", ok)
    assert (ok>0) == (s!=frozenset(bd))

def endpoint_relations():
    for a,b in product(("01","11"),("00","10")):
        edge = {k:bd[k] for k in ("i","c","+")}
        chain = {k:bd[k] for k in ("i","*")}
        signs = set()
        delay = False
        for frame, r in ((edge,"+"), (chain,"*")):
            vals = algebra(frame)[0]
            for x,y in product(vals,repeat=2):
                def mask(k):
                    return str(int(k in x))+str(int(k in y))
                if mask("i")!=a or ("c" in frame and mask("c")!=b):
                    continue
                p,c = pair(frame,x,y)
                assert "i" in p and "i" not in c
                if r=="+":
                    assert "c" in p and "c" in c
                    signs.add(1 if "+" in p else 0)
                else:
                    delay |= "*" not in p
        assert delay == (a=="01")
        assert signs == {("01","00"):{1}, ("01","10"):{0},
                         ("11","10"):{0,1}, ("11","00"):{0}}[(a,b)]
        print("masks",a,b,"delay",delay,"edge signs",sorted(signs))
endpoint_relations()

def relation_minimum():
    # A relation entry is a subset of two signs, encoded by 0,1,2,3.
    for total in range(2,5):
        good_shapes = []
        for ni in range(1,total):
            nc = total-ni
            examples = 0
            for delayed in powerset(range(ni)):
                for a in product(range(4),repeat=ni*nc):
                    at_delay=[a[i*nc+j] for i in delayed for j in range(nc)]
                    if (3 in a and 3 not in at_delay
                        and any(k&1 for k in at_delay)
                        and any(k&2 for k in at_delay)):
                        examples += 1
            if examples:
                good_shapes.append((ni,nc))
        print("abstract endpoint budget",total,"possible shapes",good_shapes)
        assert good_shapes == ([(2,2),(3,1)] if total==4 else [])
relation_minimum()

# Each of the two tag images is covered by a triangle.
def triangle(side):
    # J has I vertices 0,1 and C vertex 2. K has the same partition.
    frame = {u:set(powerset(u))-{frozenset()} for u in powerset(range(3)) if u}
    def bit(u):
        if side=="J":
            return 2 not in u or 1 not in u
        return not {0,1}<=u
    p = {u for u in frame if bit(u)}
    c = {u for u in frame if u=={2}}
    assert d_holds(frame,p,c)
    return frame,p,c

def check_combined():
    a,pa,ca = triangle("J")
    b,pb,cb = triangle("K")
    empty=frozenset()
    points = {(s,t) for s in [empty,*a] for t in [empty,*b] if s or t}
    c = {(s,t) for s,t in points if (not s or s in ca) and (not t or t in cb)}
    p = c | {(s,t) for s,t in points if (not s and t in pb) or (not t and s in pa)}
    # Check D directly on the 63 nonempty teams without enumerating all upsets.
    def imp(a,b):
        return {x for x in points if all(not(y[0]<=x[0] and y[1]<=x[1])
                                         for y in a-b)}
    i = imp(c,set())
    e = c|i
    assert imp(i,set())==c
    assert imp(imp(p,set()),set())==points and c<=p
    assert imp(i,p) & imp(imp(p,e),e) <= e|p
    print("combined simplex checks",len(points),"teams")
check_combined()
print("All finite checks passed.")
