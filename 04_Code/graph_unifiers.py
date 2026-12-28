"""Finite tests and graph substitution exporter for graph-unifiers.tex.
Python 3.10+, standard library only.

python graph_unifiers.py --test
python graph_unifiers.py --vertices 5 --edges 12 23 34 45 51 --out cycle5.json
python graph_unifiers.py --vertices 3 --complete --out K3.json

Each two-character edge uses one-based vertex names (through 9), or use 2,10.
Each row of the exported formula DAG has an operation then its arguments.
A variable has a string name. Other arguments are indices of previous rows.
"""
from argparse import ArgumentParser
from itertools import combinations, product
from functools import reduce
import json

class Formulas:
    def __init__(self):
        self.nodes, self.ids = [], {}
        self.bot, self.top = self.node("0"), self.node("1")
        self.p, self.q, self.z = [self.atom(x) for x in "pqz"]

    def node(self, *row):
        if row not in self.ids:
            self.ids[row] = len(self.nodes)
            self.nodes.append(row)
        return self.ids[row]

    def atom(self, name):
        return self.node("var", name)

    def both(self, a, b):
        if not a or not b:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.node("and", *sorted([a, b]))

    def either(self, a, b):
        if 1 in (a, b):
            return 1
        if not a or a == b:
            return b
        if not b:
            return a
        return self.node("or", *sorted([a, b]))

    def meet(self, *args):
        return reduce(self.both, args, self.top)

    def join(self, *args):
        return reduce(self.either, args, self.bot)

    def imp(self, a, b):
        if a == 0 or a == b or b == 1:
            return 1
        if a == 1:
            return b
        return self.node("imp", a, b)

    def neg(self, a):
        return self.imp(a, 0)

    def dn(self, a):
        return self.neg(self.neg(a))

    def D(self, a):
        return self.imp(self.dn(a), a)

    def export(self, **roots):
        live = self.cone(*roots.values())
        new = {u:i for i,u in enumerate(live)}
        out = []
        for u in live:
            name,*args = self.nodes[u]
            out.append([name, *args] if name=="var" else [name, *(new[i] for i in args)])
        return dict(nodes=out, **{s:new[i] for s,i in roots.items()})

    def cone(self, *roots):
        live, work = set(), list(roots)
        while work:
            u = work.pop()
            if u in live:
                continue
            live.add(u)
            row = self.nodes[u]
            if row[0] in ("and", "or", "imp"):
                work.extend(row[1:])
        return sorted(live)



def premise(f,p,q):
    I,C = f.neg(q),f.dn(q)
    e = f.join(C,I)
    d,n = f.imp(I,p),f.imp(p,e)
    l = f.imp(n,e)
    T,R = f.join(n,l), f.join(e,d)
    N,W = f.imp(n,R),f.imp(d,T)
    Q = f.imp(f.meet(N,f.imp(W,T)),R)
    return f.meet(f.dn(p),f.imp(C,p),f.imp(l,f.join(e,p)),Q)


def template(f, m, Z, args=None):
    """Z is a set of pairs i<j, indices start at zero."""
    if args is None:
        args = [f.atom('u')] + [f.atom('x'+str(i+1)) for i in range(m)]
    u,*x = args
    C,I = f.neg(u),f.dn(u)
    e = f.join(C,I)
    roles = range(1<<m)
    def exact(A):
        return f.meet(*(f.dn(t) if A>>i & 1 else f.neg(t) for i,t in enumerate(x)))
    rows = [f.meet(I,exact(A)) for A in roles]
    rest = [f.meet(C,exact(1 | 1<<i)) for i in range(1,m)]
    cols = [f.meet(C,f.neg(f.join(*rest)))] + rest
    def guard(a,b):
        return f.dn(f.join(a,b))
    V = f.join(*(f.meet(guard(rows[A],cols[i]),x[i])
                 for A in roles for i in range(m) if A>>i & 1))
    Mix = f.imp(f.imp(V,e),e)
    Free = f.imp(rows[0],u)
    tests = []
    for A,B in combinations(roles,2):
        ok = all((min(i,j),max(i,j)) in Z for i in range(m)
                 for j in range(m) if (A>>i & 1) and (B>>j & 1))
        if ok:
            E = f.join(rows[A],rows[B])
            tests.append(f.imp(guard(rows[A],rows[B]),f.imp(f.imp(u,E),E)))
    return f.meet(Free,*tests,Mix), f.meet(C,f.D(x[0]))


def upsets(n):
    points = list(range(1,1<<n))
    cones = [[i for i,t in enumerate(points) if t&s==t] for s in points]
    values = [b for b in range(1<<len(points))
              if all(not (b>>i&1) or all((b>>j)&1 for j in C)
                     for i,C in enumerate(cones))]
    return cones,values


def tensor_var(values,nvars,k,npoints):
    """One bit per valuation, using radix len(values) for the variables."""
    count = len(values)
    stride = count**k
    repeat = count**(nvars-k-1)
    out = []
    for i in range(npoints):
        val = sum(((1<<stride)-1)<<(j*stride) for j,x in enumerate(values) if (x>>i)&1)
        word = stride*count
        block = val
        filled,total = 0,0
        r = repeat
        while r:
            if r&1:
                total |= block<<filled
                filled += word
            block |= block<<word
            word *= 2
            r //= 2
        out.append(total)
    return out


def verify(f,roots,n,m):
    """Evaluate all m+1 letter valuations on M_n simultaneously."""
    cones,values = upsets(n)
    N = len(values)**(m+1)
    full = (1<<N)-1
    names = ['u']+['x'+str(j+1) for j in range(m)]
    inputs = {name:tensor_var(values,m+1,k,len(cones)) for k,name in enumerate(names)}
    env = {0:[0]*len(cones),1:[full]*len(cones)}
    for idx in f.cone(*roots):
        op,*args = f.nodes[idx]
        if idx<2:
            continue
        if op=='var':
            env[idx] = inputs[args[0]]
            continue
        X,Y = (env[j] for j in args)
        if op=='and':
            env[idx] = [a&b for a,b in zip(X,Y)]
        elif op=='or':
            env[idx] = [a|b for a,b in zip(X,Y)]
        else:
            bad = [a&~b for a,b in zip(X,Y)]
            env[idx] = [full ^ reduce(int.__or__,(bad[j] for j in C)) for C in cones]
    for r in roots:
        assert env[r][-1]==full, (n,m,r,(full ^ env[r][-1]).bit_count())
    return N


def graph_from_edges(f,m,P,Q):
    """Compute the conflict graph from all raw endpoint and root masks."""
    masks = list(range(1<<(m+1)))
    names = ['u']+['x'+str(j+1) for j in range(m)]
    # bit 0 and 1 denote the two endpoints, bit 2 their pair
    impl = [[sum(1<<i for i,C in enumerate([1,2,7]) if not (a&~b&C))
             for b in range(8)] for a in range(8)]
    meet = [[a&b for b in range(8)] for a in range(8)]
    join = [[a|b for b in range(8)] for a in range(8)]
    ops = dict(imp=impl,**{'and':meet,'or':join})
    cone = f.cone(P,Q)
    steps = [(idx,ops[op],a,b) for idx in cone for op,*args in [f.nodes[idx]]
             if op in ops for a,b in [args]]
    varids = [f.atom(x) for x in names]
    def outputs(A,B,R):
        z = [0]*len(f.nodes)
        z[1] = 7
        for j,u in enumerate(varids):
            z[u] = ((A>>j)&1) | (((B>>j)&1)<<1) | (((R>>j)&1)<<2)
        for i,op,a,b in steps:
            z[i] = op[z[a]][z[b]]
        return z[P],z[Q]
    cols = {a for a in masks if outputs(a,a,a)[1]&1}
    rows = set(masks)-cols
    neighbours = {a:set() for a in rows}
    negative = set()
    for a in rows:
        for b in masks:
            r = a & b
            while True:
                p,q = outputs(a,b,r)
                if b in cols and p&4:
                    neighbours[a].add(b)
                if b in rows and not p&4:
                    negative.add((a,b))
                if not r:
                    break
                r = (r-1)&a&b
    G = {(c,d) for a,b in negative for c in neighbours[a] for d in neighbours[b]}
    assert not any(c==d for c,d in G)
    return cols,G,neighbours

def test_graph(m,Z,nmax):
    f = Formulas()
    P,Q = template(f,m,Z)
    cols,G,neighbours = graph_from_edges(f,m,P,Q)
    canonical = [2|(2<<i) for i in range(m)]
    roles = {c:canonical.index(c) if c in canonical else 0 for c in cols}
    assert {(roles[a],roles[b]) for a,b in G} == Z|{(j,i) for i,j in Z}
    assert all((canonical[i],canonical[j]) in G for i,j in Z)

    # Build the lifting substitution to the very same template,
    # computing the sets of roles from the measured endpoint behaviour.
    xs = [f.atom('u')]+[f.atom('x'+str(i+1)) for i in range(m)]
    C,I = f.dn(Q),f.neg(Q)
    e = f.join(C,I)
    A = {a:{roles[c] for c in val} for a,val in neighbours.items()}
    tags = {r:f.meet(*(f.dn(x) if r>>j&1 else f.neg(x) for j,x in enumerate(xs)))
            for r in range(1<<(m+1))}
    lifted = [f.meet(I,P)]
    for i in range(m):
        T = f.dn(f.join(*(t for r,t in tags.items()
                          if (i in A[r] if r in A else i in {0,roles[r]}))))
        lifted.append(f.meet(T,f.imp(C,Q),f.join(e,P)))
    P2,Q2 = template(f,m,Z,lifted)
    checks = [premise(f,P,Q),f.imp(P,P2),f.imp(P2,P),f.imp(Q,Q2),f.imp(Q2,Q)]
    return sum(verify(f,checks,n,m) for n in range(1,nmax+1))


def run_tests():
    count = total = 0
    for m in range(1,4):
        pairs = list(combinations(range(m),2))
        for code in range(1<<len(pairs)):
            Z = {edge for j,edge in enumerate(pairs) if code>>j&1}
            N = test_graph(m,Z,4 if m==1 else 3)
            count += 1
            total += N
            print('vertices',m,'edges',len(Z),'graph mask',code,'valuations',N)
    for m in (4,5):
        for Z in (set(combinations(range(m),2)),{(i,i+1) for i in range(m-1)}|{(0,m-1)}):
            N = test_graph(m,Z,2)
            count += 1
            total += N
            print('vertices',m,'edges',len(Z),'valuations',N)
    print('Passed',count,'graphs and',total,'graph-valuation pairs.')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--test',action='store_true')
    ap.add_argument('--vertices',type=int)
    ap.add_argument('--complete',action='store_true')
    ap.add_argument('--edges',nargs='*',default=[])
    ap.add_argument('--out')
    args = ap.parse_args()
    if args.test:
        run_tests()
    if args.vertices:
        m = args.vertices
        if m<1:
            ap.error('A graph must have a vertex.')
        edges = set(combinations(range(m),2)) if args.complete else set()
        for s in args.edges:
            i,j = sorted(int(x)-1 for x in (s.split(',') if ',' in s else s))
            if not 0<=i<j<m:
                ap.error('Need two distinct one-based vertex indices per edge.')
            edges.add((i,j))
        f = Formulas()
        P,Q = template(f,m,edges)
        data = f.export(J=premise(f,f.p,f.q),P=P,Q=Q,check=premise(f,P,Q))
        data['vertices'] = m
        data['edges'] = [[a+1,b+1] for a,b in sorted(edges)]
        output = json.dumps(data,indent=1)
        if args.out:
            with open(args.out,'w',encoding='utf-8') as out:
                out.write(output+'\n')
        else:
            print(output)


if __name__ == '__main__':
    main()
