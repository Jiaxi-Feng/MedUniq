"""Construct the formula of fixed-premise.pdf. Python 3.10+, standard library.

python fixed_premise.py --self-test
python fixed_premise.py --tiles tiles.json --output formula.json

A tile in the input JSON array has sides [west,east,south,north].
The output nodes form a directed acyclic graph. Each row is [op,arg,...].
For var the argument is the variable name. For and/or/imp the arguments
are indices of earlier rows. The two nullary operations are 0 and 1.
Only p,q,z occur in the exported formula. This is a reduction, not a
decision procedure for periodic tiling.
"""
from argparse import ArgumentParser
from itertools import combinations, product, islice
from functools import reduce
import json


class Formulas:
    def __init__(self):
        self.nodes, self.ids = [], {}
        self.bot, self.top = self.node("0"), self.node("1")
        self.p, self.q, self.z = [self.atom(x) for x in "pqz"]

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

    def premise(self):
        p, q = self.p, self.q
        d = self.join(p, q)
        e = self.meet(self.imp(p, q), self.imp(q, p))
        return self.imp(self.imp(e, d), d)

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
                assert args[0] in ("p", "q", "z")
                out.append([op] + args)
            else:
                out.append([op] + [index[x] for x in args])
        return {"premise": index[A], "conclusion": index[B],
                "implication": index[main], "nodes": out}


def selectors(f, n):
    """Finite reduced order in Lemma 5, including the comparison point J."""
    rows = []
    def new(mask, *above):
        rows.append((mask, above))
        return len(rows)-1
    T = new(3)
    a, b, w = (new(mask, T) for mask in (2, 1, 0))
    X, Y, Z = new(0, w, a), new(0, w, b), new(0, w, a, b)
    U, V = new(0, X, b), new(0, Y, a)
    J = new(0, X, Y, Z)
    layer = [new(0, t, Z) for t in (X, Y, U, V)]
    while len(layer) < n:
        layer = [new(0, u, v) for u, v in islice(combinations(layer, 2), n)]
    chi, psi = [], []
    for mask, above in rows:
        c = [f.p, f.q]
        pos = [x for x, bit in zip(c, (2, 1)) if mask & bit]
        missing = [x for x in c if x not in pos]
        theta = f.join(*(chi[v] for v in above))
        defect = f.join(*missing, *(f.imp(chi[v], psi[v]) for v in above))
        chi.append(f.meet(*pos, f.imp(defect, theta)))
        psi.append(theta)
    return rows, layer[:n], chi, psi


def graph_formula(f, tiles):
    """Temporary formula B^circ with the colour markers and w."""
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
    p, q, w = f.p, f.q, f.atom("w")
    pq = f.meet(p, q)
    Gamma = [f.dn(pq)]
    E = f.join(*(read(w, *group) for group in groups))
    for axis in (H, V):
        for a, b in zip(axis, axis[1:]+axis[:1]):
            hab = f.join(guard(a), guard(b))
            Gamma += [
                f.imp(f.meet(guard(a,b), read(pq,a), read(pq,b)), f.join(p,q)),
                f.imp(f.meet(guard(a,b), pq), hab),
                f.imp(f.meet(guard(a,b), f.imp(p,hab)), f.join(guard(b),read(w,b)))]
    for i, j in product(range(4), repeat=2):
        a, b = H[i], V[j]
        cells = [tile(i,j,t) for t in K]
        no_tile = f.meet(*(f.imp(f.meet(read(p,a,c), read(p,b,c)), omit(a,b,c))
                           for c in cells))
        Gamma.append(f.imp(no_tile, f.join(omit(a,b), read(w,*cells))))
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
                Gamma.append(f.imp(f.meet(*(read(p,*edge) for edge in edges)),
                                   omit(*vertices)))
    return f.imp(f.meet(*Gamma), E), colors


def encode(f, graph, n, debugging=None):
    p, q, z = f.p, f.q, f.z
    rows, roots, c, s = selectors(f, n)
    D = f.meet(p,q,z)
    S = f.meet(p,q,f.neg(z))
    L = f.meet(f.neg(p),f.neg(q),z)
    legal = f.dn(f.join(D,S,L))
    def read(x, *parts):
        return f.imp(f.dn(f.join(*parts)), x)
    FS = f.join(*(f.imp(c[i],s[i]) for i in roots))
    E = f.join(f.neg(D), f.neg(L), read(FS,S))
    F = f.join(E, read(z,D))
    K = f.imp(p, f.join(f.neg(D), f.neg(S)))
    bits = [f.imp(read(c[i],S), f.join(read(s[i],S),K)) for i in roots]
    vals = {"p":read(p,D), "q":read(q,D), "w":read(z,D,L)}
    vals.update({"b"+str(i):v for i,v in enumerate(bits)})
    core = f.relative(graph, E, vals)
    if debugging is not None:
        debugging.update(vals, active_bottom=E, full_test=F, relative=core)
    return f.imp(f.meet(legal, f.imp(core,F)), F)


def compile_tiles(tiles):
    f = Formulas()
    if not tiles:
        return f.export(f.top)
    assert all(len(t) == 4 for t in tiles)
    graph, colors = graph_formula(f, tiles)
    return f.export(encode(f, graph, len(colors)))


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


def check_small():
    f = Formulas()
    A = f.premise()
    count, good = 0, 0
    for n in range(1, 5):
        ups = simplex(n)
        full = (1 << len(ups)) - 1
        pers = [s for s in range(full+1) if all(
            not ((s >> i) & 1) or not (cone & ~s) for i, cone in enumerate(ups))]
        for p, q in product(pers,repeat=2):
            count += 1
            out, = eval_bits(f, [A], {"p":p, "q":q}, ups)
            def mask(i):
                return 2*((p >> (i-1)) & 1) + ((q >> (i-1)) & 1)
            direct = all(mask(team) or any(
                not mask(part) and all(mask(sub) in (0,3)
                    for sub in range(1,part+1) if sub & part == sub)
                for part in range(1,team+1) if part & team == part)
                for team in range(1,1<<n))
            assert (out == full) == direct
            if out != full:
                continue
            good += 1
            term = {1 << i:mask(1 << i) for i in range(n)}
            assert not {1,2}.issubset(term.values())
            for team in range(1,1<<n):
                core = sum(v for v,m in term.items() if v & team and m == 3)
                other = [m for v,m in term.items() if v & team and m != 3]
                predicted = mask(core) if core else 3
                for m in other:
                    predicted &= m
                assert mask(team) == predicted
    print("All persistent p,q valuations on simplices of sizes 1..4:", count,
          "of which",good,"force the premise")


def check_selectors(n=24):
    f = Formulas()
    rows, roots, chi, psi = selectors(f,n)
    cones = []
    for i,(mask, parents) in enumerate(rows):
        u = 1 << i
        for p in parents:
            u |= cones[p]
        cones.append(u)
    vals = {v:one(m & k for m,_ in rows) for v,k in (("p",2),("q",1))}
    formulas = [f.premise()] + chi + psi
    A, *rest = eval_bits(f, formulas, vals, cones)
    assert A == (1 << len(rows))-1
    for i,c in enumerate(rest[:len(rows)]):
        assert c & ~rest[i+len(rows)] == 1 << i

    # Check all crossing states of the product with deletion of two
    # copies of the finite order, excluding the unused comparison state.
    actual = set(j for i in roots for j in range(len(rows)) if cones[i] & (1<<j))
    pts = sorted(actual)+[-1]
    pair = list(product(pts,repeat=2))[:-1]
    idx = {p:i for i,p in enumerate(pair)}
    succ = {a:[b for b in pts if b==-1 or (a!=-1 and (cones[a] >> b)&1)]
            for a in pts}
    def prod_up(i,j):
        return sum(1<<idx[a,b] for a,b in product(succ[i],succ[j]) if max(a,b)>=0)
    ups = [prod_up(i,j) for i,j in pair]
    masks = [rows[max(a,b)][0] if min(a,b)<0 else 0 for a,b in pair]
    vals = {v:one(m & k for m in masks) for v,k in (("p",2),("q",1))}
    A, *res = eval_bits(f,[f.premise()] + [chi[i] for i in roots] +
                       [psi[i] for i in roots], vals, ups)
    assert A == (1 << len(pair))-1
    for a,i in enumerate(roots):
        assert res[a] & ~res[a+n] == (1<<idx[i,-1]) | (1<<idx[-1,i])
    print("Selector roots:", n, "auxiliary order:",len(rows),
          "tested states of two copies:",len(pair))


def data_test(tiles, board, valid):
    """Check Gamma on a finite test order of the designated teams.

    Include the full team, all vertices and pairs, every cell triangle
    and both kinds of five-vertex adjacency tests. This is a diagnostic
    on a suborder, not an exhaustive enumeration of the full simplex.
    """
    f = Formulas()
    graph, colors = graph_formula(f,tiles)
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
    steps, negs = set(),set()
    for line in (H,V):
        for i,a in enumerate(line):
            for j,b in enumerate(line):
                if (j-i)%4==1:
                    (steps if (j-i)%len(line)==1 else negs).add(frozenset((a,b)))
    teams = {universe}
    for size in (1,2):
        teams.update(frozenset(t) for t in combinations(universe,size))
    for (i,j),u in cell.items():
        ni,nj = (i+1)%width,(j+1)%height
        steps.update([frozenset((u,H[i])),frozenset((u,V[j]))])
        teams.add(frozenset((u,H[i],V[j])))
        teams.add(frozenset((u,cell[ni,j],H[i],H[ni],V[j])))
        teams.add(frozenset((u,cell[i,nj],H[i],V[j],V[nj])))
    teams = sorted(teams,key=lambda t:(len(t),sorted(t)))
    assert teams[-1] == universe
    ups = [one(s<=t for s in teams) for t in teams]
    group_sets = {g:frozenset(i for i,c in enumerate(groups) if c==g) for g in set(groups)}
    vals = {"p":one(len(t)==1 or t in steps for t in teams),
            "q":one(len(t)==1 or t in negs for t in teams),
            "w":one(any(t < g for g in group_sets.values()) for t in teams)}
    vals.update({"b"+str(i):one(len(t)==1 and color[next(iter(t))]!=c for t in teams)
                 for i,c in enumerate(colors)})
    A,B = eval_bits(f,[f.premise(),graph],vals,ups)
    assert A == (1 << len(teams))-1
    assert (not (B & (1<<(len(teams)-1)))) == valid
    print("Data test",width,"x",height,"designated teams",len(teams),"tiling",valid)


def check_ternary():
    """Evaluate all three raw bits and readings on a finite product.
    Here we use four data vertices and the finite cones themselves
    with doubled terminals, plus a common least external point.
    """
    f = Formulas()
    rows, roots, _, _ = selectors(f, 4)
    allup = []
    for i, (mask, parents) in enumerate(rows):
        allup.append({i}.union(*(allup[u] for u in parents)))
    s_points = [(i,v) for i,w in enumerate(roots) for v in sorted(allup[w] | {-1})]
    s_points.append((-1,-1))
    data = range(16)   # 0 denotes absence
    scan = range(-1,len(s_points))  # -1 denotes absence of this coordinate
    sr = len(s_points)-1
    def us(j):
        if j == -1:
            return [-1]
        if j == sr:
            return list(scan)
        i,v = s_points[j]
        if v <= 0:
            return [-1,j]
        return [-1]+[t for t,(a,b) in enumerate(s_points)
                     if i==a and (b==-1 or b in allup[v])]
    uset = {j:us(j) for j in scan}
    coords = [u for u in product(data,scan,(0,1)) if u!=(0,-1,0)]
    rank = {u:i for i,u in enumerate(coords)}
    def up(x,j,t):
        sub = [i for i in data if i & x == i]
        return sum(1<<rank[other] for other in product(sub,uset[j],range(t+1))
                   if other in rank)
    ups = [up(*v) for v in coords]
    w = {1,2,3,4,8}
    def pq(x,j,t):
        if t:
            return 0
        if j<0:
            if x.bit_count()==1:
                return 3
            return {3:2,9:1}.get(x,0)
        if j==sr:
            return 0
        i,v = s_points[j]
        if x:
            return 2 if v==0 and x==1<<i else 0
        return rows[max(0,v)][0]
    def zz(x,j,t):
        if j>=0:
            return False
        if t:
            return not x or x in w
        return x!=15
    vals = {v:one(pq(*u) & k for u in coords) for v,k in (("p",2),("q",1))}
    vals["z"] = one(zz(*u) for u in coords)
    bs = [f.atom("b"+str(i)) for i in range(4)]
    graph = f.meet(f.imp(bs[0],f.join(f.p,bs[3])),
                   f.imp(bs[2], f.imp(f.atom("w"),f.q)),
                   f.dn(bs[3]))
    debug = {}
    B = encode(f,graph,4,debug)
    A, ternary, *readings = eval_bits(f,[f.premise(), B, *debug.values()],vals,ups)
    bits = dict(zip(debug,readings))
    assert A == (1<<len(coords))-1
    assert bits["active_bottom"] == one(not (x and j==sr and t) for x,j,t in coords)
    assert bits["full_test"] == one(u!=(15,sr,1) for u in coords)
    raw = {"p":one(pq(i,-1,0)&2 for i in range(1,16)),
           "q":one(pq(i,-1,0)&1 for i in range(1,16)),
           "w":one(i in w for i in range(1,16))}
    raw.update({"b"+str(j):one(not(i&(1<<j)) for i in range(1,16)) for j in range(4)})
    raw["relative"], = eval_bits(f,[graph],raw,simplex(4))
    for key,value in raw.items():
        observed = one(bits[key] & (1<<rank[x,sr,1]) for x in range(1,16))
        assert observed==value,(key,observed,value)
    assert bool(ternary & (1<<rank[15,sr,1])) == bool(raw["relative"] & (1<<14))
    print("Ternary decoding on",len(coords),"product points, active slice size 15")


def self_test():
    check_small()
    check_selectors()
    check_ternary()
    data_test([[0,0,0,0]], [[0]*4 for j in range(4)], True)
    tiles = [[0,1,0,0],[1,0,0,0]]
    board = [[i%2 for i in range(8)] for j in range(4)]
    data_test(tiles,board,True)
    board[0][2] = 1
    data_test(tiles,board,False)
    e = compile_tiles(tiles)
    print("Two-tile ternary DAG nodes:",len(e["nodes"]))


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
