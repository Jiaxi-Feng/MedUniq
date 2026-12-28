"""Check both template families and the sharp example of cofinal-decision.pdf.

Exhaust all states of the templates, including their subteams. Compute the
formula values by Kripke semantics and compare successor sets to the abstract
tables in the proof. The lower bound for all team models is proved in the
paper, not by enumerating all upfamilies on seven vertices.
"""
from itertools import product
from collections import Counter


def check(first, second, third, fourth):
    letters = 'A'*first + 'E'*second + 'B'*third + 'D'*fourth
    n = len(letters)
    root = (1 << n)-1
    def counts(t):
        v = Counter(ch for i,ch in enumerate(letters) if (t>>i)&1)
        return tuple(v[x] for x in 'AEBD')
    def active(v):
        x,y,b,h = v
        if not fourth:
            return x+y >= 2 or b>=3 or bool(x and b>=2)
        return x>=2 or bool(x and y) or h>=2 or bool(h and b) or b>=3 or bool(x and (h or b>=2))
    C = {t:counts(t) for t in range(1,root+1)}
    L = {t for t in C if active(C[t])}
    assert all(t.bit_count()>=2 for t in L)
    up = {t:{u for u in L if u&t==u} for t in L}
    def imp(s,t):
        return {v for v in L if up[v].isdisjoint(s-t)}
    c = {t for t in L if sum(C[t][2:])==0}
    w = {t for t in L if sum(C[t][:2])==0}
    a,d = imp(c,set()),imp(w,set())
    e = c|w
    Rc,Rw = e|a,e|d
    F = e|a|d
    r = imp(a&d,set())
    nr = imp(r,Rc)
    left = imp(d,nr|imp(nr,Rc))
    right = imp(a,r|imp(r,Rw))
    assert root in (left&right)-F
    f,g,j = imp(a&r,Rw),imp(d&r,Rc),imp(d&nr,Rc)
    sharp = root not in F|r|f|g|j|imp(f,F)|imp(g,F)|imp(j,F)
    assert sharp == (n==8)
    outside = {'X':{'X'}, 'Y':{'Y'}, 'N':{'N'},
               'Q+':{'Q+','Y'}, 'Q-':{'Q-','Y','N'},
               'P1':{'P1','X'}, 'P2':{'P2','X','N'},
               'P3':{'P3','P1','X','N'}}
    def region(t):
        if t in c: return 'X'
        if t in w: return 'Y'
        if t in a&d: return 'N'
        if t in a: return 'Q+' if t in r else 'Q-'
        if t in d: return 'P1' if t in r else 'P2' if t in nr else 'P3'
        return 'Both'
    labels = {t:region(t) for t in L}
    def predict(x,y,b,h):
        available = {'X','Y'}
        if x: available |= {'Q-','N'}
        if y: available.add('Q+')
        if b: available.add('P1')
        if h: available.add('P2')
        if x and b>=2: available.add('P3')
        return available
    for t in L:
        available = {labels[z] for z in up[t]}
        if t in F:
            assert available == outside[labels[t]]
            continue
        x,y,b,h = C[t]
        assert ((t in f),(t in g),(t in j)) == (not y,not b,not h)
        assert available-{'Both'} == predict(x,y,b,h)
        # On the template, counts are the canonical representatives of
        # the abstract flags. A smaller count permits exactly the table
        # changes, subject to the two pure activity conditions.
        reach = set()
        for i,k,l,m in product(*(range(s+1) for s in C[t])):
            first_active = (i>=2 or (i and k)) if fourth else i+k>=2
            second_active = m>=2 or (m and l) or l>=3
            if first_active and second_active:
                reach.add((i,k,l,m))
        assert {C[u] for u in up[t]-F} == reach
    return len(L), len(L-F), sharp


if __name__ == '__main__':
    roots = [(x,y,3,0) for x,y in product((1,2),range(3)) if x+y>=2]
    roots += [(x,y,b,h) for x,y,b,h in product((1,2),range(2),range(4),(1,2))
              if x+y>=2 and b+h>=2]
    points = both = examples = 0
    for model in roots:
        p,q,sharp = check(*model)
        points += p
        both += q
        examples += sharp
        if sharp:
            print('Sharp example A,E,B,D =',model)
    print(len(roots),'roots,',points,'active teams,',both,'with both pure successors.')
    assert examples == 1
    print('All assertions passed.')
