"""Deletion lemma for ml-exchanges. Uses only the Python standard library."""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def edges(r,n):
    # list pairs in lexicographic order of (larger,smaller)
    return [(i,j) for j in range(n) for i in range(min(j,r))]

@lru_cache(None)
def roles(r,n):
    e=edges(r,n)
    t=[]
    for v in combinations(range(n),3):
        i,j,k=v
        if k<r or i>=r: continue
        mask=sum(1<<x for x in v)
        if j<r:
            t.append((mask,e.index((i,j)),e.index((i,k)),e.index((j,k))))
        else:
            t.append((mask,-1,e.index((i,j)),e.index((i,k))))
    return t

def observations(r,n,x):
    # A = all negative omission, J = omitted opposite, T = upper both.
    A,J,T=[],[],[]
    for u,h,i,j in roles(r,n):
        if h==-1:
            if x[i]!=x[j]: T.append(u)
        elif x[i]!=x[j]:
            (T if x[h] else J).append(u)
        elif not x[h]:
            if x[i]:return None  # G
            A.append(u)
    B,C=set(),set()
    for j in J:
        for a in A:
            u=j|a
            if pop(u)==4 and not any(t&u==t for t in T):return None # L
        for t in T:
            u=j|t
            if pop(u)!=4:continue
            (C if any(a&u==a for a in A) else B).add(u)
    return A,B,C

def pop(s): return bin(s).count('1')

def certs():
    for r in range(2,5):
        e=edges(r,5)
        ps=[]
        for f in permutations(range(r)):
            for g in permutations(range(r,5)):
                w=f+g
                ps.append([e.index(tuple(sorted((w[i],w[j])))) for i,j in e])
        for x in product((0,1),repeat=len(e)):
            q=observations(r,5,x)
            if q is None or not q[1] or not q[2]:continue
            if any(tuple(x[i] for i in p)<x for p in ps):continue
            yield r,dict(zip(e,x)),q

def pieces(cs,d):
    for r,X,(A,B,C) in cs:
        for D in combinations(range(5),d):
            E=sorted(set(range(5))-set(D))
            m=sum(i<r for i in E)
            mt=sum(1<<i for i in D)
            yield r,X,D,E,m,all(mt&a==mt for a in A),all(mt&b==mt for b in B)

def amalgams(cs,d):
    l=list(pieces(cs,d))
    for k,(r,X,D,E,m,a,b) in enumerate(l):
        for s,Y,F,W,g,c,e in l[:k+1]:
            if g!=m or not ((a or e) and (c or b)):continue
            t=r+s-m
            # Number the glued rows first. The first team comes first within each colour.
            v=[i if i<r else t+i-r for i in range(5)]
            I=set(v[i] for i in D)
            J=set(range(5+d))-set(v)
            for p in permutations(E[:m]):
                for q in permutations(E[m:]):
                    w=dict(zip(W,[v[i] for i in p+q]))
                    w.update(zip(F,sorted(J)))
                    Z={(v[i],v[j]):h for (i,j),h in X.items()}
                    Y1={tuple(sorted((w[i],w[j]))):h for (i,j),h in Y.items()}
                    if any(y in Z and Z[y]!=h for y,h in Y1.items()):continue
                    Z.update(Y1)
                    yield t,Z,I,J

def test(cs,d):
    n=5+d
    cnt=Counter()
    for r,z,I,J in amalgams(cs,d):
        cnt['glued']+=1
        unknown=[i for i,e in enumerate(edges(r,n)) if e not in z]
        x=[z.get(e,0) for e in edges(r,n)]
        cnt['filled']+=2**len(unknown)
        for values in product((0,1),repeat=len(unknown)):
            for i,val in zip(unknown,values):x[i]=val
            f=observations(r,n,x)
            if f is None:continue
            cnt['local']+=1
            A,B,C=f
            def link(i,j):
                ij=(1<<i)|(1<<j)
                return (any(not a&ij for a in A) and any(not b&ij for b in B))
            if any(link(i,j) for i in I for j in J):continue
            cnt['indirect']+=1
            assert any(any(link(i,k) for i in I) and any(link(k,j) for j in J)
                       for k in set(range(n))-I-J), (r,x,I,J)
    print(d,dict(cnt),flush=True)
if __name__=='__main__':
    cs=list(certs())
    print([(r,''.join(str(z) for z in x.values())) for r,x,_ in cs])
    for d in (2,3,4,5):test(cs,d)
