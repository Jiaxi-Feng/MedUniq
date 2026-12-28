"""Check the mixed product in singleton-axis.pdf, using Python 3 only.

We use the smaller size N=8. Each group of four has a 3-edge
colouring, and three permutations of a 7-cycle colouring suffice.
Each possible successor of each product position is checked.
"""
from itertools import combinations


def closure(edges):
    vertices = set().union(*(set(e) for e in edges))
    up = {x: {x} for x in vertices}
    for x,y in edges:
        up[x].add(y)
    for v in vertices:
        for x in vertices:
            if v in up[x]:
                up[x].update(up[v])
    assert all(x==y or x not in up[y] for x in up for y in up[x])
    return up


def check(asymmetric):
    # A prime denotes an extra A-axis atom. The extra coatom s lies
    # over u alone in example 1 and over both u and v in example 2.
    A = ['a', 'a*'] + (["a'"] if asymmetric else [])
    U, D = ['u','v'], ['p','q']
    R = set(U + D + ['s','z'])
    edges = [('r','a'),('r','b'),('a','a*'),('u','s'),('s','z')]
    edges += [(x,y) for x in ['a','b'] for y in U]
    edges += [(x,y) for x in U + ['a*'] for y in D] + [(x,'z') for x in D]
    edges += [('r',"a'"), ("a'","a*"), ("a'","v")] if asymmetric else [('v','s')]
    up = closure(edges)
    def minima(a):
        return sorted(t for t in up[a]&R if not any(t!=v and t in up[v] for v in up[a]&R))
    def colours(q):
        return sorted(up[q]-{q,'z'})
    assert minima('a*') == D and minima('b') == U
    assert not any(set(minima(a)) == {'u'} for a in A)
    n = 8
    I = tuple(range(n))
    # A team is specified by its omitted indices.
    omissions = [frozenset(J) for k in range(n) for J in combinations(I,k)]
    def cell(v):
        return {J:v(J) for J in omissions}
    bottom, top = ('0',), ('1',)
    rows = {bottom:cell(lambda J: 'r' if not J else 'b'),
            top:cell(lambda J: 'a*' if not J else ('p' if J=={0} else 'q' if J=={1} else 'z'))}
    arrows = []
    for a in set(A)-{'a*'}:
        choices = minima(a)
        def regular(J):
            if not J:
                return a
            if len(J)==1:
                return choices[min(J)%len(choices)]
            if len(J)==2:
                i,j = sorted(J)
                if i%len(choices)==j%len(choices):
                    q = choices[i%len(choices)]
                    L = colours(q)
                    # If the group has four vertices, the nonzero
                    # XOR distances give the three perfect matchings.
                    d = (i//len(choices)) ^ (j//len(choices))
                    return L[(d-1)%len(L)] if L else 'z'
            return 'z'
        rows[('regular',a)] = cell(regular)
    for alpha, v in [(a,j) for a in U for j in I]:
        a = "a'" if asymmetric and alpha=='v' else 'a'
        delta = next((x for x in minima(a) if x!=alpha),alpha)
        assert set(minima(a)) == {delta,alpha}
        assert up[delta]-{delta} <= up[alpha]
        rest = [i for i in I if i!=v]
        E,L = colours(delta),colours(alpha)
        def exceptional(J):
            if not J:
                return a
            if v in J:
                if len(J)==1:
                    return delta
                if len(J)==2:
                    index = rest.index(next(iter(J-{v})))
                    return E[index] if index<len(E) else 'z'
                return 'z'
            if len(J)==1 or level==1:
                return alpha
            if level==2:
                return alpha if len(J)==2 else L[c]
            if len(J)==2:
                i,j = sorted(rest.index(i) for i in J)
                d = min(j-i,len(rest)-(j-i))
                return L[(d-1+c)%len(L)]
            return 'z'
        key = (alpha,v)
        for level in (1,2,3):
            for c in range(1 if level==1 else len(L)):
                row = key+(level,c)
                rows[row] = cell(exceptional)
                if level==2:
                    arrows.append((key+(1,0),row))
                if level==3:
                    arrows.extend((key+(2,k), row) for k in range(len(L)))
    arrows.extend((bottom,k) for k in rows if k!=bottom)
    arrows.extend((k,top) for k in rows if k!=top)
    order = closure(arrows)
    bits = {'r':(0,0),'b':(0,1)} | {x:(1,0) for x in A} | {x:(1,1) for x in R}
    later = {J:[K for K in omissions if J<=K] for J in omissions}
    tests = comparisons = 0
    for x,row in rows.items():
        for J,q in row.items():
            assert bits[q]==(x!=bottom,bool(J))
            seen = {rows[t][K] for t in order[x] for K in later[J]}
            assert seen==up[q], (x,J,q,seen,up[q])
            tests += 1
            comparisons += len(order[x])*len(later[J])
    print('Asymmetric' if asymmetric else 'Symmetric',len(rows),'rows,',tests,'positions,',
          comparisons,'comparable pairs. Passed.')


if __name__ == '__main__':
    check(True)
    check(False)
