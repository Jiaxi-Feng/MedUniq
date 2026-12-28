"""A height-five mixed order with two branching axes.

Verify the full ordinary product table of branching-axes.pdf using immediate
successors on both axes. No external libraries are required. A row poset
with bottom and top suffices because every such finite order has a simplex
cover. The two pure axes are two-point chains.
"""
from itertools import combinations


def frame():
    edges = {}
    def add(x,*ys):
        edges.setdefault(x,set()).update(ys)
    for i in '01':
        add('r','a'+i,'b'+i)
        add('a'+i,'a*','d'+i)
        add('b'+i,'b*','d'+i)
        add('d'+i,'B'+i)
        add('a*','B'+i)
        add('B'+i,'z')
        for j in '01':
            add('a'+i,'g'+i+j)
            add('b'+j,'g'+i+j)
            add('g'+i+j,'U','B'+j)
    add('b*','U')
    add('U','z')
    add('z')
    def cone(x):
        return {x}.union(*(cone(y) for y in edges[x]))
    labels = tuple(edges)
    bits = {x:1<<i for i,x in enumerate(labels)}
    targets = {x:sum(bits[y] for y in cone(x)) for x in labels}
    assert all('U' not in cone('d'+i) for i in '01')
    return bits,targets


def group(v):
    return str(v//6)


def build():
    # Positions on the first axis are given in top-to-bottom order.
    # A row consists of its table-reading function and direct successors.
    rows = []
    vertices = tuple(range(12))
    def cap(p):
        if not p: return 'a*'
        if len(p)==1 and p[0]%6==0: return 'B'+group(p[0])
        return 'z'
    rows.append((cap,()))
    def branch(i,chosen,marked):
        q = {k:('d'+i if k in chosen else 'g'+i+group(k)) for k in vertices}
        v = chosen[0] if marked else -1
        byname = {c:tuple(k for k in vertices if q[k]==c) for c in set(q.values())}
        def reading(shift):
            def value(p):
                if not p: return 'a'+i
                if len(p)==1: return q[p[0]]
                if len(p)>=3: return 'U' if marked and shift<0 and v not in p else 'z'
                k,l = p
                if v in p:
                    return 'B'+i if group(k)==group(l) else 'z'
                if q[k]!=q[l]:
                    return 'U' if marked and shift<0 else 'z'
                name = q[k]
                if shift<0: return name
                if name[0]=='d': return 'B'+i
                G = byname[name]
                assert len(G)>=4
                near = (G.index(l)-G.index(k)) in (1,len(G)-1)
                return 'B'+group(k) if near ^ bool(shift) else 'U'
            return value
        n = len(rows)
        rows.extend([(reading(0),(0,)),(reading(1),(0,)),(reading(-1),(n,n+1))])
        return n+2
    lower = []
    for start in (0,6):
        for chosen in combinations(range(start,start+6),2):
            lower.append(branch(group(start),chosen,False))
    for v in vertices:
        lower.append(branch(group(v),(v,),True))
    def base(p):
        if not p: return 'r'
        if len(p)<=2 and group(p[0])==group(p[-1]): return 'b'+group(p[0])
        return 'b*'
    rows.append((base,tuple(lower)))
    return rows


if __name__=='__main__':
    bits,targets=frame()
    rows=build()
    root=(1<<12)-1
    omitted=[tuple(i for i in range(12) if not (s>>i)&1) for s in range(root+1)]
    # Only one successor bitset for each cell is needed.
    seen=[]
    checks=0
    for i,(read,children) in enumerate(rows):
        current=[0]*(root+1)
        for s in range(1,root+1):
            key=read(omitted[s])
            x=bits[key]
            for c in children:
                x |= seen[c][s]
            j=s
            while j:
                step=j&-j
                x |= current[s-step]
                j-=step
            assert x==targets[key],(i,s,key,x,targets[key])
            assert (key[0] in ('r','b'))==(i==len(rows)-1)
            assert (key[0] in ('r','a'))==(s==root)
            current[s]=x
            checks+=1
        seen.append(current)
    assert seen[-1][-1]==sum(bits.values())
    print(len(bits),'mixed points,',len(rows),'rows,',root,'columns.')
    print(checks,'mixed cells verified for both projection bits and exact cone images.')
