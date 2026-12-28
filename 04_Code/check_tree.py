"""Check the finite upset cover, and embeddings after adjoining one leaf.
Use only the standard library. Parent indices precede children.
"""
from itertools import product
from collections import Counter


def parts(u):
    x = u
    while x:
        yield x
        x = (x - 1) & u


def bits(s):
    while s:
        v = s & -s
        yield v.bit_length()-1
        s -= v


def cones(parent):
    C = [1 << i for i in range(len(parent)+1)]
    for j in reversed(range(1,len(C))):
        C[parent[j-1]] |= C[j]
    return C


def check(parent,stats):
    c = cones(parent)
    n = len(c)
    V = (1 << n)-1
    leaves = sum(1 << j for j in range(n) if c[j] == 1 << j)
    # Choose the least leaf above each node.
    rep = [(C & leaves) & -(C & leaves) for C in c]
    def image(A):
        v = 0
        for i in bits(A):
            if c[i] & A == c[i]:
                v |= 1 << i
            v |= rep[i]
        return v
    def closed(A):
        return all(c[i] & A == c[i] for i in bits(A))
    vals = {A:image(A) for A in parts(V)}
    U = {A for A in parts(V) if closed(A)}
    assert set(vals.values()) == U
    for A,v in vals.items():
        assert {vals[B] for B in parts(A)} == {u for u in U if u & v == u}
        stats["cones"] += 1
    for p in range(n):
        ext = {u:u | ((1 << n) if u & (1 << p) else 0) for u in U}
        for u in U:
            assert ext[u] & V == u
            # The old colours at p are inherited by the new child.
            assert ((ext[u] >> n) & 1) == ((u >> p) & 1)
        stats["attachments"] += 1
    stats["trees"] += 1


if __name__ == "__main__":
    stats = Counter()
    for n in range(1,8):
        for parent in product(*(range(i) for i in range(1,n))):
            check(parent,stats)
    print(dict(stats))
