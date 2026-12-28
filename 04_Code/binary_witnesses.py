"""Construct the binary reduction of binary-witnesses.pdf (Python 3.10+).

python binary_witnesses.py --self-test
python binary_witnesses.py --tiles example_wang.json --output binary_wang.json

Input tiles have sides [west,east,south,north]. In the output directed
acyclic graph, each node is [op,arg,...]. The arguments of var are a
name, those of and/or/imp are earlier indices, and 0 and 1 are constants.
No decisions about the existence of a torus are required for compilation.
"""
from argparse import ArgumentParser
from itertools import combinations, product
from functools import reduce
import json


class Formulas:
    def __init__(self):
        self.nodes, self.ids = [], {}
        self.bot, self.top = self.node("0"), self.node("1")
        self.p, self.q = [self.atom(x) for x in "pq"]

    def node(self, *row):
        if row not in self.ids:
            self.ids[row] = len(self.nodes)
            self.nodes.append(row)
        return self.ids[row]

    def atom(self, name):
        return self.node("var", name)

    def both(self, a, b):
        if not a or not b:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.node("and", *sorted([a, b]))

    def either(self, a, b):
        if 1 in (a, b):
            return 1
        if not a or a == b:
            return b
        if not b:
            return a
        return self.node("or", *sorted([a, b]))

    def meet(self, *args):
        return reduce(self.both, args, self.top)

    def join(self, *args):
        return reduce(self.either, args, self.bot)

    def imp(self, a, b):
        if a == 0 or a == b or b == 1:
            return 1
        if a == 1:
            return b
        return self.node("imp", a, b)

    def neg(self, a):
        return self.imp(a, 0)

    def dn(self, a):
        return self.neg(self.neg(a))

    def ops(self):
        p, q = self.p, self.q
        X = self.meet(p,q)
        S = self.meet(p,self.neg(q))
        T = self.meet(self.neg(p),q)
        g = lambda *x: self.dn(self.join(*x))
        L = lambda x: self.imp(g(X), x)
        def signs(Y, u):
            loss = self.join(g(X),g(Y))
            n = self.imp(u,loss)
            return self.imp(g(X,Y),n), self.imp(g(X,Y),self.imp(n,loss))
        d0, d1 = signs(S,p)
        r0, r1 = signs(T,q)
        E = self.join(*(self.neg(y) for y in [X,S,T]))
        return g(X,S,T), L, d0, d1, r0, r1, E

    def flip(self, row):
        return self.relative(row,0,{"p":self.q,"q":self.p})

    def premise(self):
        _, L, d0, d1, r0, r1, E = self.ops()
        R, Q = self.join(E,r0,r1),self.join(E,L(self.q))
        one = self.imp(self.meet(d1,self.imp(R,Q)),self.join(Q,self.imp(Q,R)))
        return self.meet(one, self.flip(one))

    def cone(self, *roots):
        live, work = set(), list(roots)
        while work:
            u = work.pop()
            if u in live:
                continue
            live.add(u)
            row = self.nodes[u]
            if row[0] in ("and", "or", "imp"):
                work.extend(row[1:])
        return sorted(live)

    def relative(self, root, bottom, values):
        tr = {0: bottom, 1: 1}
        ops = {"and": self.both, "or": self.either, "imp": self.imp}
        for u in self.cone(root):
            if u in tr:
                continue
            op, *args = self.nodes[u]
            if op == "var":
                tr[u] = self.join(bottom, values[args[0]])
            else:
                tr[u] = ops[op](*(tr[a] for a in args))
        return tr[root]

    def export(self, B):
        A = self.premise()
        main = self.imp(A, B)
        live = self.cone(A, B, main)
        index = {u: i for i, u in enumerate(live)}
        out = []
        for u in live:
            op, *args = self.nodes[u]
            if op == "var":
                assert args[0] in ("p", "q")
                out.append([op] + args)
            else:
                out.append([op] + [index[x] for x in args])
        return {"premise": index[A], "conclusion": index[B],
                "implication": index[main], "nodes": out}


def graph_formula(f, tiles):
    """The two parts of the temporary diagram with colour markers."""
    H = [("H", i) for i in range(4)]
    V = [("V", j) for j in range(4)]
    tile = lambda i, j, t: ("T", i, j, t)
    K = range(len(tiles))
    groups = [(v,) for v in H + V] + [
        tuple(tile(i, j, t) for t in K) for i, j in product(range(4), repeat=2)]
    colors = [c for group in groups for c in group]
    marks = [f.atom("b"+str(i)) for i in range(len(colors))]
    names = {c: f.meet(*(x if j != i else f.neg(x) for j, x in enumerate(marks)))
             for i, c in enumerate(colors)}
    names[colors[0]] = f.neg(f.join(*(names[c] for c in colors[1:])))
    def guard(*cs):
        return f.dn(f.join(*(names[c] for c in cs)))
    def read(term, *cs):
        return f.imp(guard(*cs), term)
    def omit(*cs):
        return f.join(*(f.neg(names[c]) for c in cs))
    p, q, ell = f.p, f.q, f.atom("ell")
    pq = f.meet(p, q)
    Gamma = [f.dn(pq)]
    E = f.join(*(read(p, *group) for group in groups))
    for axis in (H, V):
        for a, b in zip(axis, axis[1:]+axis[:1]):
            hab = f.join(guard(a), guard(b))
            Gamma += [
                f.imp(guard(a), f.dn(ell) if a[1]%2 else f.neg(ell)),
                f.imp(f.meet(guard(a,b), f.imp(q,hab)), f.join(guard(b),read(p,b)))]
    for i, j in product(range(4), repeat=2):
        a, b = H[i], V[j]
        cells = [tile(i,j,t) for t in K]
        no_tile = f.meet(*(f.imp(f.meet(read(p,a,c), read(p,b,c)), omit(a,b,c))
                           for c in cells))
        Gamma.append(f.imp(no_tile, f.join(omit(a,b), read(p,*cells))))
        for t, u in product(K, repeat=2):
            c = tile(i,j,t)
            for vertical in (False, True):
                if vertical:
                    if tiles[t][3] == tiles[u][2]:
                        continue
                    b1 = V[(j+1)%4]
                    c1 = tile(i,(j+1)%4,u)
                    edges = [(b,b1),(a,c),(b,c),(a,c1),(b1,c1)]
                    vertices = [a,b,b1,c,c1]
                else:
                    if tiles[t][1] == tiles[u][0]:
                        continue
                    a1 = H[(i+1)%4]
                    c1 = tile((i+1)%4,j,u)
                    edges = [(a,a1),(a,c),(b,c),(a1,c1),(b,c1)]
                    vertices = [a,a1,b,c,c1]
                Gamma.append(f.imp(f.meet(read(q,*edges[0]),*(read(p,*e) for e in edges[1:])),
                                   omit(*vertices)))
    return f.meet(*Gamma), E, colors


def encode(f, gamma, z, n, debug=None):
    """Return B_q and keep intermediate formulas for optional tests."""
    assert n >= 1
    p, q = f.p, f.q
    legal, L, d0, d1, r0, r1, E = f.ops()
    meet, join, imp = f.meet, f.join, f.imp
    pq = meet(p,q)
    U = [imp(L(pq),join(E,meet(join(d0,d1),join(r0,r1))))]
    GD, GJ, GM = d1, meet(d0,r1), meet(d0,r0)
    val = {"p":imp(d1,join(E,L(p))), "q":imp(d1,join(E,L(q))),
           "ell":imp(d1,join(E,r1))}
    if debug is not None:
        debug["E0"] = E
    for i in range(n):
        notJ = imp(GJ,E)
        loss = join(E,GJ,notJ)
        N = imp(L(q),loss)
        P = imp(N,loss)
        newD, C = imp(GM,E),imp(GD,E)
        # L is only applied to q and p & q. Keep its two new values.
        newL = {x:imp(notJ,join(E,L(x))) for x in (q,pq)}
        L = newL.__getitem__
        U.append(imp(L(pq),join(loss,N,P)))
        val["b"+str(i)] = imp(newD,join(loss,P))
        GD, GJ, GM = newD, meet(C,N), meet(C,P)
        E = loss
        if debug is not None:
            debug["E"+str(i+1)] = E
            debug["N"+str(i+1)],debug["P"+str(i+1)] = N,P
            debug["L"+str(i+1)] = L(q)
    bottom = join(E,C)
    relative = f.relative(gamma,bottom,val)
    goal = f.relative(z,bottom,val)
    if debug is not None:
        debug.update(val,active_bottom=bottom,relative=relative,goal=goal,
                     uniform=meet(*U), legal=legal)
    return imp(meet(legal,*U,relative),goal)


def compile_tiles(tiles):
    f = Formulas()
    if not tiles:
        return f.export(f.top)
    assert all(len(t) == 4 for t in tiles)
    gamma, z, colors = graph_formula(f,tiles)
    B = encode(f,gamma,z,len(colors))
    return f.export(f.join(B,f.flip(B)))


def eval_bits(f, roots, vals, ups):
    """Truth set algebra of a finite order. Bit i denotes point i."""
    size = len(ups)
    allbits = (1 << size) - 1
    cache = {}
    results = {0:0, 1:allbits}
    for u in f.cone(*roots):
        op, *args = f.nodes[u]
        if u in results:
            continue
        if op == "var":
            results[u] = vals[args[0]]
            continue
        a, b = (results[x] for x in args)
        if op == "and":
            results[u] = a & b
        elif op == "or":
            results[u] = a | b
        else:
            bad = a & ~b
            if bad not in cache:
                cache[bad] = sum(1 << i for i, cone in enumerate(ups) if not (cone & bad))
            results[u] = cache[bad]
    return [results[u] for u in roots]


def one(inputs):
    return sum(1 << i for i,yes in enumerate(inputs) if yes)


def simplex(n):
    sets = list(range(1, 1 << n))
    return [one((s & t) == s for s in sets) for t in sets]



def simplex_fast(n):
    def row(t):
        u = t
        a = 0
        while u:
            a |= 1 << (u-1)
            u = (u-1)&t
        return a
    return [row(t) for t in range(1,1<<n)]


def edge_vals(n, S, T, d, r, pe, qe):
    """Inputs are vertex indices and edge masks. No truths on large teams."""
    pair = lambda x,y:(1<<x)|(1<<y)
    a = {1<<v for v in range(n) if v not in T}|set(pe)
    b = {1<<v for v in range(n) if v not in S}|set(qe)
    a.update(pair(x,y) for x,y in product(d,S))
    b.update(pair(x,y) for x,y in product(r,T))
    return {"p":sum(1<<(x-1) for x in a), "q":sum(1<<(x-1) for x in b)}


def check_six():
    f = Formulas()
    A = f.premise()
    ups = simplex_fast(6)
    seen = 0
    # Edges 02,13 are the homogeneous pairs, 01,23 the comparisons.
    # The other mixed edges vary freely. Two optional p bits are irrelevant.
    for marks in product((0,1),repeat=6):
        e = [5,10]+[v for v,x in zip((3,12,9,6),marks[:4]) if x]
        a = [v for v,x in zip((5,10),marks[4:]) if x]
        vals = edge_vals(6,[4],[5],range(4),[1,3],a,e)
        if all(marks[:4]):
            vals["q"] |= (1<<15)-1  # q throughout the four-vertex data face
        ok, = eval_bits(f, [A], vals, ups)
        # All mixed signs must be identical when both pure pairs force q.
        assert bool(ok & (1<<62)) == (len(set(marks[:4]))==1)
        seen += 1
    print("Six-vertex valuations:",seen)


def check_code():
    f = Formulas()
    # Four vertices, four marker classes, J2 repeated, a spare marker,
    # and both anchors. Each group of indices in the list is a bit class.
    data = list(range(4))
    marks = [[4],[5,6],[7],[8]]
    spare = [9]
    r = [1,3,4]
    pe = {9}
    qe = {3,12}
    pair = lambda a,b:(1<<a)|(1<<b)
    bits = []
    for i,group in enumerate(marks):
        ones = set(data)-{i}
        ones.update(x for k in marks[i+2:] for x in k)
        ones.update(spare)
        qe.update(pair(a,b) for a,b in product(group,ones))
        bits.append(sum(1<<v for v in ones))
    val = edge_vals(12,[10],[11],data,r,pe,qe)
    ups = simplex_fast(12)
    b = [f.atom("b"+str(i)) for i in data]
    g = f.meet(f.imp(b[0],f.join(b[2],f.p)),f.imp(f.atom("ell"),f.q),
               f.imp(f.neg(b[3]),f.join(b[2],b[1])))
    z = f.imp(f.meet(b[1],b[2]),f.q)
    debug = {}
    B = encode(f,g,z,4,debug)
    A,btest,*values = eval_bits(f,[f.premise(),B,*debug.values()],val,ups)
    read = dict(zip(debug,values))
    assert A == read["legal"] == read["uniform"] == (1<<len(ups))-1
    mask = lambda a:sum(1<<x for x in a)
    m = [mask(group) for group in marks]
    active = 0
    raw = {p: s & 0x7fff for p,s in val.items()}
    raw.update({"b"+str(i):one(not (t&(1<<i)) for t in range(1,16)) for i in data})
    raw["ell"] = one(not t&5 for t in range(1,16))
    raw["relative"],raw["goal"] = eval_bits(f,[g,z],raw,simplex(4))
    for t in range(1,4096):
        at = lambda name:bool(read[name] & (1<<(t-1)))
        retained = (t&3072)==3072
        remain = t&1023
        assert at("E0") == (not (retained and remain))
        for i,group in enumerate(m):
            retained = retained and (t&group)!=0
            remain &= ~group
            tag = str(i+1)
            assert at("E"+tag)==(not (retained and remain))
            if retained and remain:
                assert at("N"+tag) == (not (remain&bits[i]))
                assert at("P"+tag) == (not (remain&~bits[i]))
                assert at("L"+tag) == bool(val["q"] & (1<<(remain-1)))
        assert at("active_bottom") == (not (retained and t&15))
        if not at("active_bottom"):
            active += 1
            for k,u in raw.items():
                assert at(k) == bool(u & (1<<((t&15)-1))),(k,t)
        else:
            assert at("relative") and at("goal")
    # A deliberately bad mark to just one of the two J2 vertices.
    val["q"] ^= 1 << (pair(0,6)-1)
    bad, = eval_bits(f,[debug["uniform"]],val,ups)
    assert bad != (1<<len(ups))-1
    print("Full simplex code test, teams:",len(ups),"active:",active)


def check_union():
    # A tiny full two-face model. Four data edges and two marker bits.
    # On each face there are two data vertices, J1, J2 and the two anchors.
    f = Formulas()
    g = f.meet(f.imp(f.atom("ell"),f.atom("b0")),
               f.imp(f.neg(f.atom("ell")),f.atom("b1")))
    B = encode(f,g,f.p,2)
    ups = simplex_fast(12)
    pair = lambda a,b:(1<<a)|(1<<b)
    S, T = [4,11],[5,10]
    d = [0,1,7,8]
    r = [1,2,6,7]
    # Both data pairs omit the goal of their own orientation.
    for qedge in [0,1]:
        qe = {pair(1,2),pair(0,3)}
        if qedge:
            qe.add(pair(0,1))
        pe = {e<<6 for e in qe}
        val = edge_vals(12,S,T,d,r,pe,qe)
        A, b, c, dis = eval_bits(f,[f.premise(),B,f.flip(B),f.join(B,f.flip(B))],val,ups)
        assert A == (1<<len(ups))-1
        assert not b & (1<<(63-1))
        assert not c & (1<<((63<<6)-1))
        assert not dis & (1<<(len(ups)-1))
    print("Symmetric two-face tests: 2 x",len(ups),"teams")


def data_test(tiles, board, valid):
    """Check Gamma on a finite test order of the designated teams.

    Include the full team, all vertices and pairs, every cell triangle
    and both kinds of five-vertex adjacency tests. This is a diagnostic
    on a suborder, not an exhaustive enumeration of the full simplex.
    """
    f = Formulas()
    gamma, z, colors = graph_formula(f,tiles)
    width, height = len(board[0]),len(board)
    assert width%4 == height%4 == 0
    H, V = list(range(width)), list(range(width,width+height))
    color = [("H",i%4) for i in range(width)]+[("V",j%4) for j in range(height)]
    cell = {}
    for i,j in product(range(width),range(height)):
        cell[i,j] = len(color)
        color.append(("T",i%4,j%4,board[j][i]))
    groups = [c[:3] if c[0]=="T" else c for c in color]
    universe = frozenset(range(len(color)))
    steps, incidences = set(),set()
    for line in (H,V):
        for i,a in enumerate(line):
            for j,b in enumerate(line):
                if (j-i)%len(line)==1:
                    steps.add(frozenset((a,b)))
    teams = {universe}
    for size in (1,2):
        teams.update(frozenset(t) for t in combinations(universe,size))
    for (i,j),u in cell.items():
        ni,nj = (i+1)%width,(j+1)%height
        incidences.update([frozenset((u,H[i])),frozenset((u,V[j]))])
        teams.add(frozenset((u,H[i],V[j])))
        teams.add(frozenset((u,cell[ni,j],H[i],H[ni],V[j])))
        teams.add(frozenset((u,cell[i,nj],H[i],V[j],V[nj])))
    group_sets = {g:frozenset(i for i,c in enumerate(groups) if c==g) for g in set(groups)}
    teams.update(group_sets.values())
    for line in (H,V):
        for u in line:
            teams.add(group_sets[(color[u][0],(color[u][1]+1)%4)]|{u})
    for i,j in product(range(width),range(height)):
        teams.add(group_sets[("T",i%4,j%4)]|{H[i],V[j]})
    teams = sorted(teams,key=lambda t:(len(t),sorted(t)))
    assert teams[-1] == universe
    # Subset incidence via the bit set of teams containing each vertex.
    contains = {v:one(v in t for t in teams) for v in universe}
    allbits = (1<<len(teams))-1
    ups = [allbits ^ reduce(int.__or__,(contains[v] for v in universe-t),0) for t in teams]
    vals = {"p":one(t in incidences or any(t < g for g in group_sets.values()) for t in teams),
            "q":one(len(t)==1 or t in steps for t in teams),
            "ell":one(len(t)==1 and color[next(iter(t))][0]!="T"
                      and color[next(iter(t))][1]%2 for t in teams)}
    vals.update({"b"+str(i):one(len(t)==1 and color[next(iter(t))]!=c for t in teams)
                 for i,c in enumerate(colors)})
    G,Z = eval_bits(f,[gamma,z],vals,ups)
    assert not (Z & (1<<(len(teams)-1)))
    assert bool(G & (1<<(len(teams)-1))) == valid
    print("Data test",width,"x",height,"designated teams",len(teams),"tiling",valid)


def self_test():
    check_six()
    check_code()
    check_union()
    data_test([[0,0,0,0]], [[0]*8 for j in range(8)], True)
    tiles = [[0,1,0,0],[1,0,0,0]]
    board = [[i%2 for i in range(8)] for j in range(8)]
    data_test(tiles,board,True)
    board[0][2] = 1
    data_test(tiles,board,False)
    e = compile_tiles(tiles)
    assert {x[1] for x in e["nodes"] if x[0]=="var"}=={"p","q"}
    print("Two-tile binary DAG nodes:",len(e["nodes"]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tiles")
    parser.add_argument("--output")
    parser.add_argument("--self-test",action="store_true")
    opts = parser.parse_args()
    if opts.self_test:
        self_test()
    if opts.tiles:
        if not opts.output:
            parser.error("give --output for the formula")
        with open(opts.tiles,encoding="utf-8") as inp:
            diagram = compile_tiles(json.load(inp))
        with open(opts.output,"w",encoding="utf-8") as out:
            json.dump(diagram,out,indent=1)
            out.write("\n")
        print("Wrote",len(diagram["nodes"]),"nodes to",opts.output)
    elif not opts.self_test:
        parser.print_help()
