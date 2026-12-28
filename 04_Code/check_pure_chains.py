"""Verify both examples in two-pure-chains.pdf. Uses Python 3 only."""
from itertools import product

def closure(edges):
    nodes = set().union(*map(set, edges))
    up = {q: {q} for q in nodes}
    for a,b in edges:
        up[a].add(b)
    for z in nodes:
        for q in nodes:
            if z in up[q]:
                up[q].update(up[z])
    assert all(y == x or x not in up[y] for x in nodes for y in up[x])
    return up

def criterion(k, A, B, R, astar, bstar):
    m = {x: {t for t in R & k[x] if not any(t != s and t in k[s] for s in R & k[x])}
         for x in A | B}
    U, V = sorted(m[bstar]), sorted(m[astar])
    for a in product(A, repeat=len(U)):
        if not all(all(alpha in k[u] for u in m[x]) for alpha,x in zip(U,a)):
            continue
        for b in product(B, repeat=len(V)):
            if not all(all(beta in k[v] for v in m[y]) for beta,y in zip(V,b)):
                continue
            if all(any({alpha,beta} <= k[w] for w in R & k[x] & k[y])
                   for alpha,x in zip(U,a) for beta,y in zip(V,b)):
                return True
    return False

def check(edges, A, B, R, astar, bstar, data, height, passed):
    k = closure(edges)
    assert criterion(k,A,B,R,astar,bstar) == passed
    def ht(x):
        return 1 + max((ht(y) for y in k[x] if y != x), default=0)
    assert ht('r') == height
    projected = {'r': (0,0)} | {a:(1,0) for a in A} | {b:(0,1) for b in B} | {z:(1,1) for z in R}
    full = closure(edges + [('i0','i1'), ('j0','j1')]
                   + [(t, s+str(bit)) for t in k for s,bit in zip("ij",projected[t])])
    p, q, x_index, y_index, table = data
    x_all = (1<<p)-1
    y_all = (1<<q)-1
    def label(x,y):
        if x==0:
            return 'j'+str(int(y!=y_all))
        if y==0:
            return 'i'+str(int(x!=x_all))
        return table[x_index[x]][y_index[y]]
    teams = [(x,y) for x in range(x_all+1) for y in range(y_all+1) if x or y]
    assert label(x_all,y_all)=='r' and set(map(lambda p: label(*p),teams))==set(full)
    for x,y in teams:
        reachable = {label(u,v) for u,v in teams if (u&x)==u and (v&y)==v}
        assert reachable == full[label(x,y)], (x,y,label(x,y),reachable,full[label(x,y)])
    print(f"Passed {len(full)} labels, {p+q} vertices, {len(teams)} teams, full height {height}, test {passed}.")

# Subsets of {0,1,2} numbered by bit masks. The order of team
# numbers in this dictionary has no significance.
diamond = {7:0, 6:1, 5:2, 3:3, 4:3, 2:3, 1:3}
fork = {3:0, 1:1, 2:2}
first = [('r',x) for x in ['a1','a2','b1','b2']]
first += [(s+str(n),t) for s in 'ab' for n in [1,2] for t in ['u','v',s+'*']]
first += [(s,t) for s in ['u','v'] for t in ['L','N']]
first += [('a*','N'),('b*','L'),('L','z'),('N','z')]
check(first, {'a1','a2','a*'}, {'b1','b2','b*'}, {'u','v','L','N','z'}, 'a*', 'b*',
      (3,3,diamond,diamond,[['r','b1','b2','b*'], ['a1','u','v','L'],
                           ['a2','v','u','L'], ['a*','N','N','z']]), 5, True)
second = [('r','a'),('r','b'),('a','a*'),('a*','z')]
second += [(s,t) for s in ['a','b'] for t in ['u','v']] + [('u','z'),('v','z')]
check(second, {'a','a*'}, {'b'}, {'u','v','z'}, 'a*', 'b',
      (3,2,diamond,fork,[['r','b','b'], ['a','u','v'], ['a','v','u'], ['a*','z','z']]), 4, False)
