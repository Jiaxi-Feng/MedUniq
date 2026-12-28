"""Check the alignment lemma and the two-marker equations of regular-regions.pdf.
Run in a folder with check_downsets.py. No external libraries are required.
These finite checks do not decide the Medvedev uniqueness question.
"""
from itertools import product
from check_downsets import families


def implication(domain):
    up = {t: {u for u in domain if u&t==u} for t in domain}
    def arrow(x,y):
        failures = x-y
        return {t for t in domain if up[t].isdisjoint(failures)}
    return arrow,up


def read(L,X):
    imp, up = implication(L)
    c = {t for t in L if t&X == t}
    w = {t for t in L if t&X == 0}
    a,d = imp(c,set()),imp(w,set())
    e = c|w
    Rc,Rw = e|a,e|d
    F,E = e|a|d,w|d
    r = imp(a&d,set())
    Q = imp(d,set())
    nr,nr2 = imp(r,Rc),imp(r,Rw)
    LL,MM = imp(d,imp(nr,Rc)),imp(d,nr)
    reg = imp(d,imp(imp(nr,Rc),Rc|r)) & imp(a,imp(imp(nr2,Rw),Rw|r))
    bal = imp(imp(MM,F),F|LL)
    dual = imp(imp(LL,F),F|MM)
    G = imp(LL,F)|imp(imp(Q,E),F)
    return locals()


def alignment(T):
    L,X,F,G = [T[z] for z in ('L','X','F','G')]
    up,LL,bal,r,E = [T[z] for z in ('up','LL','bal','r','E')]
    conclusions = 0
    for t in bal-F:
        Y = t & ~X
        for s in (up[t]&LL)-F:
            x = s&X
            if any(v!=x for v in up[x]):
                continue
            assert all(x|v in r for v in bits(Y))
            assert all(z in LL for z in up[t]-F if z&X==x)
            conclusions += 1
        if t not in G:
            # A G-failure is retained on a simplex of the full first part.
            choices = [s for s in up[t]-G if s&X==t&X and len(up[s&~X])==1]
            assert choices
            for s in choices:
                assert up[s]-E == {u for u in up[s] if (u & ~X)==(s & ~X) and u&X}
                assert len(up[s]-E) == (1<<(t&X).bit_count())-1
    return conclusions


def bits(t):
    while t:
        b = t & -t
        yield b
        t -= b


def constructed(m,fail,colour):
    Z = (1<<m)-1
    n,k,s,t = (1<<i for i in range(m,m+4))
    X,Y = Z|n|k,s|t
    u = set(range(1,Z+1))-fail
    v = {z for z in u if z&colour==z}
    b = set()
    for x in range(1,X+1):
        z,S=x&Z,x&~Z
        if ((not S and z!=Z) or (S==n and (not z or z in v))
                or (S==k and (not z or z in u))):
            b.add(x)
    q = {x for x in b if not (x&~Z)}
    L = {j for j in range(1,(X|Y)+1) if
         (j&X and j&X not in b) or j&Y==Y or (j&Y and j&(n|k))}
    T=read(L,X)
    assert (X|Y) in T['reg']&T['bal']&T['dual']
    assert L-T['G']=={X|Y}
    assert L-T['E']=={x|Y for x in range(1,X+1)}
    assert {j&X for j in T['a']-T['E']}==b
    assert {j&X for j in T['Q']-T['E']}==q
    dom=set(range(1,X+1))
    imp,_=implication(dom)
    I=imp(q,set())
    J=imp(I,set())
    h=imp(I,b)
    E1=I|h
    F1=E1|imp(J,b)
    K=I|J
    ell=imp(imp(b,K),K)
    U,V=imp(h&ell,b),imp(h,b)
    assert dom-E1=={z|n|k for z in range(1,Z+1)}
    assert dom-F1=={X}
    assert {x&Z for x in U-E1}==u
    assert {x&Z for x in V-E1}==v
    return len(L)


if __name__=='__main__':
    count=steps=failures=0
    for m in range(2,6):
        for L in families(m):
            for size in range(1,m):
                X=(1<<size)-1
                if X not in L or (max(L)^X) not in L:
                    continue
                count+=1
                T=read(L,X)
                steps+=alignment(T)
                failures+=len(T['bal']-T['G'])
    print(count,'small models with both pure regions,',steps,'minimal-part instances,',
          failures,'balanced G-failures.')
    tested=total=0
    for m in (3,4):
        for fail in families(m):
            if len(fail)<2:
                continue
            for colour in range(1<<m):
                if colour in fail:
                    continue
                total+=constructed(m,fail,colour)
                tested+=1
    print(tested,'instances of the two-marker construction,',total,'active teams.')
    print('All assertions passed.')
