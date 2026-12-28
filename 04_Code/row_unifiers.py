"""Finite checks for row-unifiers.pdf. Python 3.10+, no packages required.

python row_unifiers.py --self-test
python row_unifiers.py --stage 4 --output stage4.json
python row_unifiers.py --separate 4 --output test4.json

A row of a formula DAG is [op,arg,...], where var uses a string,
0 and 1 use no arguments, and other operations use earlier node indices.
"""
from argparse import ArgumentParser
from itertools import combinations, product, islice
from functools import reduce
from random import Random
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

    def premise(self):
        e = self.join(self.neg(self.q), self.dn(self.q))
        return self.meet(self.dn(self.p), self.imp(self.imp(e,self.p), self.join(self.p,self.imp(self.p,e))))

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

def eval_bits(f, roots, vals, ups):
    """Truth set algebra of a finite order. Bit i denotes point i."""
    size = len(ups)
    allbits = (1 << size) - 1
    cache = {}
    results = {0:0, 1:allbits}
    for u in f.cone(*roots):
        op, *args = f.nodes[u]
        if u in results:
            continue
        if op == "var":
            results[u] = vals[args[0]]
            continue
        a, b = (results[x] for x in args)
        if op == "and":
            results[u] = a & b
        elif op == "or":
            results[u] = a | b
        else:
            bad = a & ~b
            if bad not in cache:
                cache[bad] = sum(1 << i for i, cone in enumerate(ups) if not (cone & bad))
            results[u] = cache[bad]
    return [results[u] for u in roots]


def one(inputs):
    return sum(1 << i for i,yes in enumerate(inputs) if yes)


def simplex(n):
    sets = list(range(1, 1 << n))
    return [one((s & t) == s for s in sets) for t in sets]



def stage(f,k,table=False):
    """Linear expression of Section 3, or the full matrix expression."""
    assert k>=1
    z = [f.atom(f"z{i}") for i in range(k+1)]
    y = f.atom("y")
    I,C = f.neg(z[0]), f.dn(z[0])
    q = f.meet(C,f.D(y))
    if table:
        rows = [f.meet(I, *(f.neg(x) for x in z[1:i]), f.dn(z[i]) if i<k else 1)
                for i in range(1,k+1)]
        cols = [f.meet(C, *(f.dn(z[i+1]) if (s>>i)&1 else f.neg(z[i+1])
                          for i in range(k))) for s in range(1<<k)]
        J = f.join(*rows,*cols,
                   *(f.dn(f.join(r,t)) for i,r in enumerate(rows)
                     for s,t in enumerate(cols) if (s>>i)&1))
        T = f.meet(*(f.imp(r,f.D(z[i+1])) for i,r in enumerate(rows)),
                   *(f.imp(t,f.D(z[0])) for t in cols))
        return f.meet(J,T),q
    P = f.meet(f.imp(I,f.D(z[k])),f.imp(C,f.dn(z[k])))
    for i in reversed(range(1,k)):
        P = f.join(f.meet(f.imp(I,z[i]), f.imp(C,f.dn(z[i]))),
                   f.meet(f.imp(I,f.neg(z[i])), P))
    dec = f.meet(*(f.join(f.neg(x),f.dn(x)) for x in z[1:]))
    return f.meet(f.join(C,P),f.imp(C,f.meet(f.D(z[0]),dec))), q


def selectors(f,n):
    """Formulas for the block labels, computed on the small order."""
    rows = [(3,()),(2,(0,)),(1,(0,)),(0,(1,)),(0,(2,)),(0,(1,2))]
    level = [3,4,5]
    while len(level)<n:
        prior = level
        level = []
        for i in range(2,len(prior)+1):
            for cover in islice(combinations(prior,i),n-len(level)):
                level.append(len(rows))
                rows.append((0,cover))
            if len(level)>=n:
                break
    yes,no,cones = [],[],[]
    for i,(mask,covers) in enumerate(rows):
        up = 1<<i
        for s in covers:
            up |= cones[s]
        cones.append(up)
        true = [v for j,v in enumerate((f.q,f.p)) if mask & (1<<j)]
        false = [v for j,v in enumerate((f.q,f.p)) if not mask & (1<<j)]
        psi = f.join(*(yes[s] for s in covers))
        bad = f.join(*false,*(f.imp(yes[s],no[s]) for s in covers))
        yes.append(f.meet(*true,f.imp(bad,psi)))
        no.append(psi)
    vals = {v:one(mask & j for mask,_ in rows) for v,j in (("p",2),("q",1))}
    bits = eval_bits(f,yes+no,vals,cones)
    for j in range(len(rows)):
        assert bits[j] & ~bits[j+len(rows)] == 1<<j
    return [(yes[i],no[i]) for i in level[:n]],rows,level[:n],cones


def separate(f,n):
    labels,rows,roots,cones = selectors(f,n)
    I,C = f.neg(f.q), f.dn(f.q)
    e = f.join(I,C)
    N = f.imp(f.p,e)
    V = N,f.imp(N,e)
    P = f.imp(I,f.p)
    M = [[f.imp(f.imp(C,u), f.join(e,f.imp(C,v),b)) for b in V] for u,v in labels]
    U = f.meet(*(f.imp(P,f.join(*pair)) for pair in M))
    rhs = f.join(*(f.imp(P,f.join(e,*(m[int(i!=j)] for j,m in enumerate(M)))) for i in range(n)))
    return f.imp(U,rhs),rows,roots,cones


def persistent(n):
    ups = simplex(n)
    return [v for v in range(1<<len(ups)) if all(not ((v>>i)&1) or not (s & ~v)
                                                   for i,s in enumerate(ups))]


def powers(mask):
    s = mask
    while s:
        yield s
        s = (s-1)&mask


def force(bits,team):
    return (bits>>(team-1))&1


def direct(n,p,q):
    full = (1<<n)-1
    if not all(force(p,1<<j) for j in range(n)):
        return False
    R = sum(1<<j for j in range(n) if not force(q,1<<j))
    C = full ^ R
    for r in powers(R):
        if force(p,r):
            for c in powers(C):
                if force(p,c) and not force(p,r|c):
                    if any(force(p,a|b) for a in powers(r) for b in powers(c)):
                        return False
    return True


def check_pairs():
    f = Formulas()
    A = f.premise()
    cases = accepted = 0
    for n in range(1,5):
        ups = simplex(n)
        allbits = (1<<len(ups))-1
        for p,q in product(persistent(n),repeat=2):
            cases += 1
            ok = eval_bits(f,[A],{"p":p,"q":q},ups)[0]==allbits
            assert ok==direct(n,p,q)
            accepted += ok
    print("Persistent pairs tested",cases,"premise true",accepted)


def check_stages():
    rng = Random(24)
    runs = 0
    for k in range(1,6):
        f = Formulas()
        p,q = stage(f,k)
        p2,q2 = stage(f,k,True)
        assert q==q2
        inputs = [f"z{i}" for i in range(k+1)]+["y"]
        for n in range(1,5):
            ups = simplex(n)
            ps = persistent(n)
            trials = product(ps,repeat=len(inputs)) if n<=2 and k<=3 else (
                [rng.choice(ps) for s in inputs] for _ in range(100))
            for v in trials:
                first,second,other = eval_bits(f,[p,q,p2],dict(zip(inputs,v)),ups)
                assert first == other and direct(n,first,second)
                runs += 1
        for i in range(k):
            for S in range(1<<k):
                codes = [2<<i, 1+(S<<1)]
                vals = {f"z{j}":one((h>>j)&1 for h in codes) for j in range(k+1)}
                vals["y"] = 3
                a,b = eval_bits(f,[p,q],vals,simplex(2))
                assert force(a,3)==((S>>i)&1) and b==2
    print("Table and linear formulas compared",runs,"plus all designated edges for k=1..5")

def simplex_fast(n):
    cones = [0]
    for i in range(1,1<<n):
        u = 1<<(i-1)
        w = i
        while w:
            low = w & -w
            u |= cones[i^low]
            w ^= low
        cones.append(u)
    return cones[1:]


def check_separation(n):
    f = Formulas()
    B,order,roots,cones = separate(f,n)
    linear = stage(f,n)
    slots = []
    total = n
    for r in roots:
        labels = [j for j in range(1,r) if (cones[r]>>j)&1]
        width = len(labels)+2
        slots.append((((1<<width)-1)<<total,total,labels))
        total += width
    mask = (1<<n)-1

    def part(team):
        if team & mask:
            return None
        for j,(block,base,labels) in enumerate(slots):
            if not team & ~block:
                return j
        return None

    def col(team,j):
        block,base,labels = slots[j]
        omitted = (block^team)>>base
        if not omitted:
            return order[roots[j]][0]
        if omitted>>len(labels):
            return 3
        chain = [v for k,v in enumerate(labels) if (omitted>>k)&1]
        if all((cones[a]>>b)&1 for a,b in zip(chain[1:],chain)):
            return order[chain[-1]][0]
        return 3

    def value(team):
        rows,cols = team & mask, team & ~mask
        j = part(cols) if cols else None
        if rows:
            if rows.bit_count()!=1:
                return 0
            if not cols:
                return 2
            return 2 if j==rows.bit_length()-1 and col(cols,j)&2 else 0
        return col(cols,j) if j is not None else 0

    ups = simplex_fast(total)
    teams = range(1,1<<total)
    vals = [value(t) for t in teams]
    p = one(v&2 for v in vals)
    q = one(v&1 for v in vals)
    allbits = (1<<len(ups))-1
    assert all(not (bits>>i)&1 or not (cone&~bits)
               for bits in (p,q) for i,cone in enumerate(ups))
    outputs = {"p":p,"q":q}
    av,bv = eval_bits(f,[f.premise(),B],outputs,ups)
    assert av==allbits and bv!=allbits
    inputs = {"z0":one(v&2 and not (t & mask) for t,v in zip(teams,vals)),"y":q}
    for j,(block,_,_) in enumerate(slots):
        inputs[f"z{j+1}"] = one(t==1<<j or not t & ~block for t in teams)
    assert eval_bits(f,list(linear),inputs,ups)==[p,q]
    print("Separator",n,"vertices",total,"teams",len(ups),"A true, B_n false, both images recovered")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test",action="store_true")
    group.add_argument("--stage",type=int)
    group.add_argument("--separate",type=int)
    parser.add_argument("--output")
    args=parser.parse_args()
    if args.self_test:
        check_pairs()
        check_stages()
        selectors(Formulas(),64)
        for i in (1,2,3):
            check_separation(i)
    else:
        f=Formulas()
        if args.stage is not None:
            if args.stage<1:
                parser.error("stage must be positive")
            p,q=stage(f,args.stage)
            data=f.export(p=p,q=q)
        else:
            if args.separate<1:
                parser.error("index must be positive")
            data=f.export(A=f.premise(),B=separate(f,args.separate)[0])
        if args.output:
            with open(args.output,"w",encoding="utf-8") as out:
                json.dump(data,out,indent=2)
        else:
            print(json.dumps(data))
