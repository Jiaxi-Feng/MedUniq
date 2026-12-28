"""Enumerate all team models on <=5 vertices and check the sharpness
argument of two-colour-downsets.pdf. No extra packages are required.
Up to permutations and colour exchange, only the size of the first
colour class matters before all families are enumerated.
"""
from itertools import combinations


def families(n):
    whole = (1 << n)-1
    order = sorted((t for t in range(1,whole) if t.bit_count()>=2),
                   key=int.bit_count, reverse=True)
    parents = {t: {t | 1<<j for j in range(n) if not t>>j & 1} for t in order}
    active = {whole}
    def gen(i):
        if i == len(order):
            yield frozenset(active)
            return
        t = order[i]
        yield from gen(i+1)
        if parents[t] <= active:
            active.add(t)
            yield from gen(i+1)
            active.remove(t)
    yield from gen(0)


def observe(L, C):
    # sets of points at which a formula holds
    c = frozenset(t for t in L if t&C == t)
    w = frozenset(t for t in L if t&C == 0)
    def impl(A,B):
        fails = A-B
        return frozenset(t for t in L if not any(t&v==v for v in fails))
    empty = frozenset()
    a, d = impl(c,empty),impl(w,empty)
    e = c|w
    F = e|a|d
    Rc, Rw = e|a, e|d
    r = impl(a&d,empty)
    left = impl(d, r|impl(r,Rc))
    right = impl(a, r|impl(r,Rw))
    f,g = impl(a&r,Rw),impl(d&r,Rc)
    root = max(L)
    decisions = root in left & right
    sharp = decisions and root not in F|r|f|g|impl(f,F)|impl(g,F)
    return decisions, sharp


def model(x,y):
    # 0 two negative, 1 a negative and a positive,
    # * two negative plus a positive.
    a = ['-','-'] if x==0 else ['-','+'] if x==1 else ['-','-','+']
    b = ['-','-'] if y==0 else ['-','+'] if y==1 else ['-','-','+']
    n = len(a)+len(b)
    signs = a+b
    minimal = [(1<<i)|(1<<j) for i,j in combinations(range(n),2)
               if (i<len(a))==(j<len(a)) or signs[i]==signs[j]=='-']
    L = frozenset(t for t in range(1,1<<n) if any(t&v==v for v in minimal))
    return observe(L,(1<<len(a))-1)


if __name__ == '__main__':
    total = valid = 0
    for n in range(2,6):
        count = 0
        for L in families(n):
            count += 1
            for size in range(n//2+1):
                good, sharp = observe(L,(1<<size)-1)
                assert not sharp,(n,L,size)
                total += 1
                valid += int(good)
        print(n,'vertices:',count,'families')
    print(total,'family/colour cases,',valid,'satisfy both decisions. No sharp instance.')
    for x in (0,1,'*'):
        for y in (0,1,'*'):
            assert model(x,y)==(True,x==y=='*')
    print('All nine constructions passed. (*,*) meets the sharp test on six vertices.')
