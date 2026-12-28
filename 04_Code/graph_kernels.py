"""Checks and formula exporter for graph-kernels.pdf. Python 3.10+.
Put graph_unifiers.py and row_unifiers.py in the same folder.

python graph_kernels.py --test
python graph_kernels.py --vertices 3 --complete --out exact3.json

The input graph uses one-based vertex numbers. The DAG schema is as in
graph_unifiers.py. B_graph uses the requested graph as source. B_star
is for the complete graph of that order, independently of the edges.
"""
import json
from argparse import ArgumentParser
from itertools import combinations
from functools import reduce
from graph_unifiers import Formulas, template, premise, verify, graph_from_edges
from row_unifiers import selectors, eval_bits


def ops(f, p, q):
    I, C = f.neg(q), f.dn(q)
    e = f.join(I,C)
    d = f.imp(I,p)
    n = f.imp(p,e)
    l = f.imp(n,e)
    S = f.join(C,f.meet(d,l))
    return I,C,e,d,n,l,S


def plus(f,p,q):
    *_,S = ops(f,p,q)
    k = f.meet(S,f.imp(f.dn(q),p))
    return f.meet(f.dn(p),premise(f,S,q),f.imp(k,p),f.imp(p,k))


def standard(f,m,Z):
    P,_ = template(f,m,Z)
    C = f.neg(f.atom("u"))
    return f.meet(P,f.imp(C,f.D(f.atom("x1")))),f.meet(C,f.D(f.atom("w")))


def masks(m):
    """Bit positions 0,1,... denote u,x1,... ."""
    assert m>=2
    row = [[3,1,5,2][A&3] | ((A&~3)<<1) for A in range(1<<m)]
    col = [7,6]+[6|(2<<i) for i in range(2,m)]
    assert len(set(row+col))==len(row)+m
    assert all(a&6==6 for a in col)
    assert all(row[A]&row[B] for A,B in combinations(range(1<<m),2) if not A&B)
    assert all(row[A]&c for A in range(1<<m) for i,c in enumerate(col) if A>>i&1)
    return row,col


def bits(f,m):
    return [f.atom('u')]+[f.atom('x'+str(j+1)) for j in range(m)]


def match(f,inputs,r):
    return f.meet(*(f.dn(x) if r>>j&1 else f.neg(x) for j,x in enumerate(inputs)))


def shared(f,m,Z,args=None):
    inputs = bits(f,m) if args is None else args
    row,col = masks(m)
    def common(a,b):
        k = a&b
        assert k
        return inputs[(k&-k).bit_length()-1]
    def guard(a,b):
        return f.dn(f.join(a,b))
    R = [match(f,inputs,r) for r in row]
    I = f.dn(f.join(*R))
    C = f.neg(I)
    e = f.join(I,C)
    other = [match(f,inputs,c) for c in col[1:]]
    K = [f.meet(C,f.neg(f.join(*other)))]+other
    A0 = range(len(R))
    V = f.join(*(f.meet(guard(R[A],K[i]),common(row[A],col[i]))
                 for A in A0 for i in range(m) if A>>i&1))
    tests = [f.imp(R[0],inputs[0]),f.imp(f.imp(V,e),e)]
    for A,B in combinations(A0,2):
        if all((min(i,j),max(i,j)) in Z for i in range(m) for j in range(m)
               if (A>>i&1) and (B>>j&1)):
            t = common(row[A],row[B])
            E = f.join(R[A],R[B])
            tests.append(f.imp(guard(R[A],R[B]),f.imp(f.imp(t,E),E)))
    return f.meet(*tests,f.imp(C,f.D(inputs[1]))),f.meet(C,f.D(inputs[2]))


def label_tests(f,k):
    data,order,roots,cones = selectors(f,k)
    p,q = f.p,f.q
    F = f.imp(f.meet(f.imp(p,q),f.imp(q,p)),f.join(p,q))
    # Disjoint even in arbitrary models, and guarded against crossing teams.
    positive = [f.meet(F,a) for a,b in data]
    vals = {'p':sum(1<<i for i,(v,_) in enumerate(order) if v&2),
            'q':sum(1<<i for i,(v,_) in enumerate(order) if v&1)}
    sig = eval_bits(f,positive+[b for a,b in data],vals,cones)
    tests = []
    for i,r in enumerate(roots):
        a,b = data[i]
        yes = [F,a]
        no = [b]
        for x,t in zip(positive+[b for a,b in data],sig):
            (yes if (t>>r)&1 else no).append(x)
        tests.append((f.meet(*yes),f.join(*no)))
    T = eval_bits(f,[t for pair in tests for t in pair],vals,cones)
    for i,r in enumerate(roots):
        assert T[2*i]&~T[2*i+1]==1<<r
    return tests


def observations(f,k):
    I,C,e,d,n,l,_ = ops(f,f.p,f.q)
    def gate(a,b,V=0):
        return f.imp(f.imp(C,a),f.join(e,f.imp(C,b),V))
    tags = label_tests(f,k)
    return d,[[gate(a,b,V) for a,b in tags] for V in (0,n,l)],tags


def graph_test(f,m,Z):
    d,(_,neg,pos),tags = observations(f,m)
    U = f.meet(*(f.imp(d,f.join(neg[i],neg[j])) for i,j in Z))
    return f.imp(U,f.join(*neg)),tags


def star(f,m):
    d,(none,neg,pos),tags = observations(f,2*m)
    U = f.meet(*(f.imp(d,f.join(neg[i+m],pos[i])) for i in range(m)))
    z0 = f.join(*none[:m])
    rhs = []
    for A in range(1<<m):
        x = f.meet(d,*(pos[i] if A>>i&1 else neg[i] for i in range(m)))
        z = f.join(z0,neg[A.bit_length()-1+m]) if A.bit_count()==1 else z0
        rhs.append(f.imp(x,z))
    return f.imp(U,f.join(*rhs)),tags


def triple_test(f,k=17):
    d,(_,neg,pos),tags = observations(f,k+1)
    u = f.meet(*(f.imp(d,f.join(pos[0],neg[i],neg[j]))
                for i,j in combinations(range(1,k+1),2)))
    rhs = f.join(*(f.imp(d,f.join(pos[0],neg[i])) for i in range(1,k+1)))
    return f.imp(u,rhs),tags


def small(f):
    I,C,e,d,n,l,S = ops(f,f.p,f.q)
    return f.imp(f.meet(d,f.imp(C,f.p)),f.join(f.p,n))


def compare(m,Z,limit):
    f = Formulas()
    p,q = shared(f,m,Z)
    cols,G,N = graph_from_edges(f,m,p,q)
    row,col = masks(m)
    role = {c:col.index(c) if c in col else 0 for c in cols}
    assert {(role[a],role[b]) for a,b in G} == Z|{(j,i) for i,j in Z}
    assert all((col[i],col[j]) in G for i,j in Z)
    target = {c:col[role[c]] for c in cols}
    for a,vals in N.items():
        target[a] = row[sum(1<<j for j in {role[c] for c in vals})]
    I,C,e,d,n,l,P = ops(f,p,q)
    inputs = bits(f,m)
    def substitute(which):
        T = f.dn(f.join(*(match(f,inputs,r) for r,t in target.items() if t>>which&1)))
        return f.meet(T,f.imp(I,P),f.join(e,P),f.imp(C,q if which==2 else p))
    a,b = shared(f,m,Z,[substitute(j) for j in range(m+1)])
    checks = [plus(f,p,q),f.imp(a,p),f.imp(p,a),f.imp(b,q),f.imp(q,b)]
    return sum(verify(f,checks,j,m) for j in range(1,limit+1))

class Teams:
    """Bit t denotes nonempty team t. Implication uses a Boolean zeta transform."""
    def __init__(self,n):
        self.n = n
        self.full = (1<<(1<<n))-2
        self.avoid = []
        for i in range(n):
            b = (1<<(1<<i))-1
            for j in range(i+1,n):
                b |= b<<(1<<j)
            self.avoid.append(b&self.full)

    def down(self,s):
        for j,v in enumerate(self.avoid):
            s |= (s&v) << (1<<j)
        return s

    def calc(self,f,roots,inputs):
        env = {0:0,1:self.full}
        for u in f.cone(*roots):
            op,*args = f.nodes[u]
            if u<2:
                continue
            if op=="var":
                env[u] = inputs[args[0]]
                continue
            a,b = [env[j] for j in args]
            if op=="imp":
                env[u] = self.full ^ self.down(a&~b)
            elif op=="and":
                env[u] = a&b
            else:
                env[u] = a|b
        return [env[j] for j in roots]


def short_block(k,i):
    """Small simplex covers for the first two selector levels.
    For four vertices, edge values are indexed by the two omitted vertices."""
    n = 3 if k<=3 else 4
    v = {1<<j:3 for j in range(n)}
    if n==3:
        for t,x in zip((3,5,6),[(2,2,2),(1,1,1),(2,1,3)][i]):
            v[t] = x
    else:
        edges = [(2,3,3,3,3,1),(2,2,2,2,2,1),(1,1,1,1,1,2),(3,2,2,1,1,3)]
        for (a,b),x in zip(combinations(range(4),2),edges[i]):
            v[15^(1<<a)^(1<<b)] = x
    return n,v


def scenario(m,Z,mode):
    """Evaluate all teams of a full model. No quotient by labels."""
    f = Formulas()
    P,Q = standard(f,m,Z)
    if mode=='graph':
        B,tags = graph_test(f,m,Z)
        R = [1<<i for i in range(m)]
        K = list(range(m))
        omit = lambda a,b: (a,b) in Z
        sign = lambda a,j: a==j
    elif mode=='star':
        B,tags = star(f,m)
        R,K = list(range(1<<m)),list(range(m))*2
        omit = lambda a,b: not a&b
        sign = lambda a,j: bool(a>>j&1) if j<m else a==1<<(j-m)
    elif mode=='triple':
        B,tags = triple_test(f,2)
        R,K = [0,0,1,1],[0,0,0]
        omit = lambda a,b: a<2 and b>=2 and b!=a+2
        sign = lambda a,j: a>=2 and j in (0,a-1)
    else:
        B,tags = small(f),[]
        R,K = [1,1],[0]
        omit = lambda a,b: False
        sign = lambda a,j: a==0
    inputs = {key:0 for key in ["u","w"]+["x"+str(i+1) for i in range(m)]}
    def put(key,t):
        inputs[key] |= 1<<t
    for t in range(1,1<<len(R)):
        if all(not omit(a,b) for a,b in combinations(range(len(R)),2) if t>>a&1 and t>>b&1):
            put("u",t)
    for j,A in enumerate(R):
        for i in range(m):
            if A>>i&1:
                put('x'+str(i+1),1<<j)
    n = len(R)
    blocks = []
    for j,c in enumerate(K):
        size,values = short_block(len(K),j) if tags else (1,{1:3})
        blocks.append(((1<<size)-1)<<n)
        for t,v in values.items():
            if v&1:
                put("w",t<<n)
            if v&2:
                put("x1",t<<n)
        for b in range(n,n+size):
            key = 'x'+str(c+1)
            put(key,1<<b)
            for a in range(len(R)):
                if sign(a,j):
                    assert R[a]>>c&1
                    put(key,(1<<b)|(1<<a))
        n += size
    T = Teams(n)
    for v in inputs.values():
        assert T.down(T.full^v)==T.full^v
    p,q = T.calc(f,[P,Q],inputs)
    ok,result,*test = T.calc(f,[plus(f,f.p,f.q),B,*[x for pair in tags for x in pair]],dict(p=p,q=q))
    assert ok==T.full
    purecols = reduce(int.__and__,T.avoid[:len(R)])
    for i in range(len(tags)):
        local = test[2*i]&~test[2*i+1]&purecols
        assert local==1<<blocks[i],(mode,i,local.bit_count(),local.bit_length(),blocks[i])
    assert not result & (1<<((1<<n)-1))
    print("full simplex:",mode,"m =",m,"vertices",n,"nonempty teams",(1<<n)-1)


def run():
    for m in range(2,10):
        masks(m)
    total = 0
    for m in range(2,4):
        edges = list(combinations(range(m),2))
        for i in range(1<<len(edges)):
            Z = {pair for j,pair in enumerate(edges) if i>>j&1}
            total += compare(m,Z,3)
    for m in (4,5):
        total += compare(m,set(combinations(range(m),2)),2)
        total += compare(m,{(i,i+1) for i in range(m-1)}|{(0,m-1)},2)
    print("shared stages, graph-valuation pairs",total)
    f = Formulas()
    triple_test(f)
    for m in range(1,4):
        Z = set(combinations(range(m),2))
        scenario(m,Z,"graph")
        if m in (1,2):
            scenario(m,Z,"star")
    scenario(3,{(0,1),(1,2)},"graph")
    scenario(1,set(),"small")
    scenario(1,set(),"triple")
    print("all checks passed")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--test',action='store_true')
    ap.add_argument('--vertices',type=int)
    ap.add_argument('--complete',action='store_true')
    ap.add_argument('--edges',nargs='*',default=[])
    ap.add_argument('--out')
    a = ap.parse_args()
    if a.test:
        run()
    if a.vertices is None:
        return
    m = a.vertices
    if m<1:
        ap.error("Empty graph.")
    Z = set(combinations(range(m),2)) if a.complete else set()
    for item in a.edges:
        i,j = sorted(int(x)-1 for x in (item.split(',') if ',' in item else item))
        if not 0<=i<j<m:
            ap.error("Need distinct valid one-based vertices.")
        Z.add((i,j))
    f = Formulas()
    P,Q = standard(f,m,Z)
    roots = dict(J_plus=plus(f,f.p,f.q),P=P,Q=Q,B_graph=graph_test(f,m,Z)[0],
                 B_star=star(f,m)[0],L_0=small(f),B_prime=triple_test(f)[0])
    if m>=2:
        roots["shared_P"],roots["shared_Q"] = shared(f,m,Z)
    data = dict(vertices=m,edges=[[i+1,j+1] for i,j in sorted(Z)],**f.export(**roots))
    s = json.dumps(data,indent=1)
    if a.out:
        with open(a.out,"w",encoding="utf-8") as out:
            out.write(s+"\n")
    else:
        print(s)


if __name__=="__main__":
    main()
