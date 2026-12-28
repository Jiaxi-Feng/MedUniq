"""Independent finite examples for the two implications in the manuscript.
A bit numbered u denotes the nonempty team with incidence vector u.
Only persistent assignments to letters are used.
"""
from functools import lru_cache, reduce
from itertools import product
import random
random.seed(8127)

class Frame:
    def __init__(self,n):
        self.n=n
        self.root=(1<<n)-1
        self.top=(1<<(1<<n))-2
        self.singles=sum(1<<(1<<i) for i in range(n))
        self.dilate=[]
        for i in range(n):
            d=1<<i
            mask=((1<<(1<<n))-1)//((1<<(d*2))-1)*((1<<d)-1)
            self.dilate.append((d,mask))
    def above(self, u):
        for d,m in self.dilate:
            u|=(u&m)<<d
        return u
    def implies(self,a,b):
        return self.top ^ self.above(a&~b)
    def value(self,g):
        @lru_cache(None)
        def ev(t):
            if t=='0': return 0
            if isinstance(t,str): return g.get(t,0)
            o,a,b=t
            return {'i':self.implies,'a':int.__and__,'o':int.__or__}[o](ev(a),ev(b))
        return ev
    def has(self,a,U=None):
        return bool((a>>(U if U is not None else self.root))&1)
    def check(self,v):
        for p,b in v.items():
            assert b<=self.top and not b&1 and b==self.implies(self.top,b),p
    def from_truth(self,f):
        return int(''.join('1' if f(U) else '0' for U in range(self.root,0,-1))+'0',2)

def binop(k,a,b):return (k,a,b)
def arrow(a,b):return ('i',a,b)
def and2(a,b):return ('a',a,b)
def or2(a,b):return ('o',a,b)
def neg(a): return arrow(a,'0')
def con(*args):return reduce(and2,args) if args else neg('0')
def dis(*args):return reduce(or2,args) if args else '0'
def eq(a,b):return and2(arrow(a,b),arrow(b,a))
def sub(t,d,guard=None):
    if isinstance(t,str):
        if guard is None:return d.get(t,t)
        if t=='0':return guard
        return or2(guard,d.get(t,t))
    return (t[0],sub(t[1],d,guard),sub(t[2],d,guard))
def nodes(t):
    if isinstance(t,str):return {t}
    return {t}|nodes(t[1])|nodes(t[2])
def k(t):return (t,t,t) if isinstance(t,str) else (t,t[1],t[2])
def Ez(c,d,h):
    I=neg(c)
    C=neg(I)
    E=dis(I,C,arrow(C,d))
    return E,or2(E,arrow(I,h))
def T(Y):
    E,Z=Ez('c','d','h')
    return arrow(arrow(sub(Y,{},E),Z),Z)
I=tuple(range(4))
J=I[1:]
bits=['b0','b1']
digits=['D'+str(i) for i in range(16)]
B=bits+['flag']+digits+['f','Eq','Op','Out']
ops=['a','o','i']
lab0=['0','*','ord']+ops+bits+['flag','f','Eq','Op','Out']
labels=lab0+digits
assert len(B)==23 and len(set(labels))==29
def label(t):return (t if t in labels else 'ord') if isinstance(t,str) else t[0]
def code(l):return (0,lab0.index(l)) if l in lab0 else (1,digits.index(l))
def tag(l):
    flag,j=code(l)
    return con('flag' if flag else neg('flag'),digits[j])
def beta(i):return con(*[p if i&(2>>j) else neg(p) for j,p in enumerate(bits)])
def gamma(S):return neg(neg(dis(*map(beta,S))))
def at(S,X):return arrow(gamma(S),X)
def delta(S):return dis(*(gamma([j for j in I if j!=i]) for i in S))
def N(p):return con(*(arrow(con(gamma([i]),neg(p)),'f') for i in J))
def U(b,a,x,y):
    return arrow(con(gamma(J),*(at([i],p) for i,p in zip(J,[a,x,y]))),dis(delta(J),b))
def P(l,a,x,y):
    z=arrow(con(gamma([1]),a),tag(l))
    return con(N(a),U('Eq',a,a,a),z,U('Op',a,x,y) if l in ops else neg('0'))
M=delta(I)
def W(D):return con(gamma(I),*(at([i],'s') for i in J),D)
def ds(s):return 'd:'+s
def raw(p):return '^'+p
def hat(p):return ds(raw(p))
def var(c,i):return c+str(i)
E0,Z0=Ez(hat('c'),hat('d'),hat('h'))
tmp=['A1','A2','A3']
def dagger(t):return sub(t,{**{b:hat(b) for b in B},**{p:var('H',i) for p,i in zip(tmp,J)}},E0)
def bracket(t):
    d={ds(s):at([0],s) for s in list(map(raw,B+['c','d','h']))+['k']}
    for i in J:
        for s in 'GLH':d[var(s,i)]=at([0,i],'u' if s=='H' else s.lower())
    return sub(t,d,M)
def row(D,Y):return arrow(W(D),bracket(Y))
def fixedtest():
    z=[neg(neg('s'))]
    for i in J:z.append(row(at(J,'Eq'), con(*(eq(var(c,1),var(c,i)) for c in 'GLH'))))
    for l in labels:
        gate=l in ops
        D=con(at([1],tag(l)),at(J,'Op' if gate else 'Eq'))
        L=dagger(P(l,*tmp))
        if gate:
            L=con(L,'L2','L3')
            G=binop(l,'G2','G3')
        elif l=='0':G=E0
        elif l=='*':G=ds('k')
        elif l=='ord':G=dis(E0,'G1')
        else:G=dis(E0,hat(l))
        z.append(row(D,con(eq('L1',L),eq('G1',G))))
    z.append(row(at(J,'Out'),eq(ds('k'),con('L1',dagger(U('Out',*tmp))))))
    z.append(arrow(con(W(at(J,'Out')),bracket(arrow(arrow('G1',Z0),Z0))),dis(M,at([0],'f'))))
    return z
Phi=fixedtest()
Omega=dis(*(at([i],'f') for i in I))
assert len(Phi)==35
def literal_marks(A):
    ms={t:'m'+str(i) for i,t in enumerate(sorted(nodes(A),key=repr))}
    def Q(t):
        root=P(label(t),*(ms[x] for x in k(t)))
        return root if isinstance(t,str) else con(root,Q(t[1]),Q(t[2]))
    Qstar=con(Q(A),U('Out',*(ms[x] for x in k(A))))
    return ms,Q,Qstar

def product_example(A, n, w, duplicate=False):
    assert not nodes(A).intersection({"c","d","h"}), "Reserved control in template"
    m,Q,q=literal_marks(A)
    bar=lambda t:sub(t,{'*':q})
    E,Z=Ez('c','d','h')
    small=Frame(n)
    small.check(w)
    old=small.value(w)
    markers=list(product(J,m))
    if duplicate:markers.append(markers[0])
    big=Frame(n+len(markers))
    v={}
    def add(p,b):v[p]=v.get(p,0)|b
    def eval_data(p):
        return old(p)
    for p in B+['c','d','h']:add(raw(p),old(p))
    add('f',old(T(bar(A))))
    add('k',old(sub(q,{},E)))
    for a in ['s','u','g','l']:add(a,small.top)
    whole={i:sum(1<<j for j,(pos,t) in enumerate(markers) if pos==i) for i in J}
    def atom(z,p):
        i,t=markers[z]
        f,d=code(label(t))
        if p in bits:return bool(i&(2>>bits.index(p)))
        if p=='flag':return bool(f)
        if p in digits:return p==digits[d]
        return p==m[t]
    leaf={p:sum(1<<a for a in range(len(markers)) if atom(a,p)) for p in bits+['flag']+digits+list(m.values())}
    for U0 in range(1,1<<len(markers)):
        b=1<<(U0<<n)
        for p,mask in leaf.items():
            if U0&~mask==0:add(p,b)
        V=[z for z in range(len(markers)) if (U0>>z)&1]
        full_eq=len({markers[z] for z in V})==1
        if full_eq:add('s',b)
        if all((U0&f)!=f for f in whole.values()):add('f',b)
        for a in 'glu':add(a,b)
        triples=list(product(*[[markers[z][1] for z in V if markers[z][0]==i] for i in J]))
        if all(a==x==y for a,x,y in triples):add('Eq',b)
        if all(not isinstance(a,str) and (a,x,y)==k(a) for a,x,y in triples):add('Op',b)
        if all(t==k(A) for t in triples):add('Out',b)
        if full_eq:
            _,t=markers[V[0]]
            for p,F in zip('glu',[sub(bar(t),{},E),sub(Q(t),{},E),m[t]]):
                add(p,old(F)<<(U0<<n))
    big.check(v)
    val=big.value(v)
    assert big.has(val(q))
    for number,f in enumerate(Phi):
        assert big.has(val(f)),(A,number)
    assert big.has(val(Omega))==small.has(old(T(bar(A))))
    if not big.has(val(Omega)):
        # Read formula values back into the data model on all nonempty subteams.
        r={p:val(raw(p))&small.top for p in B+['c','d','h']}
        def chosen(i,t):
            candidates=[z for z,u in enumerate(markers) if u==(i,t)]
            return 1<<(n+random.choice(candidates))
        def slice(p,t):
            answers=[(val(p)>>chosen(i,t))&small.top for i in J]
            assert len(set(answers))==1
            return answers[0]
        for t in m:
            r[m[t]]=slice('u',t)
            if label(t)=='ord':r[t]=slice('g',t)
        small.check(r)
        new=small.value(r)
        for t in m:
            assert slice('l',t)==new(sub(Q(t),{},E))
            assert slice('g',t)==new(sub(bar(t),{},E))
        assert not small.has(new(T(bar(A)))),(A,w,r,old(T(bar(A))),new(T(bar(A))), slice("g",A),old(E),old(Z),new(E),new(Z))
    return big.root, not big.has(val(Omega))
if __name__=="__main__":
    a=arrow('p','*')
    specially={'p':14,'b1':14,'c':4}
    assert product_example(a,2,specially)==(2047,True)
    print("Example p -> * : all 35 clauses, description true, Omega false, 2047 points.")
    print("Read back both evaluations on all 3 data teams. The translated formula fails at the full data team.")
    print("Duplicating a marker:",product_example(a,2,specially,True))
    forms=[a,'*','0','D1','b0','flag','f',arrow('g','*'),arrow('k','*'),and2('s','s'),or2('D4','*'),and2('u','g'),arrow('f','*')]
    count=negative=0
    for b in forms:
        for j in range(10):
            m,_,_=literal_marks(b)
            w={p:random.choice([0,2,4,6,14]) for p in B+list(m.values())+['h','d','p','s','k','l','g','u']}
            w['c']=random.choice([2,4])
            if j%2==0:w.update({'h':0,'d':0})
            r,bad=product_example(b,2,w)
            count+=1
            negative+=int(bad)
    print("Templates",len(forms),"data valuations",count,"including",negative,"countermodels.")
    print("Checks succeeded.")
