"""Construct the revised formulas as finite, shared syntax trees.

Each integer is an index into DAG. A binary node has two smaller indices
as children. Interning repeats a node exactly when its syntax is repeated.
Use a fixed left bracketing for finite meets and joins.
"""
from itertools import product

DAG = []
indices = {}


def node(*key):
    if key not in indices:
        indices[key] = len(DAG)
        DAG.append(key)
    return indices[key]


def atom(name):
    return node('p', name)


bot = node('bot')
hole = node('hole')


def cond(x, y):
    return node('>', x, y)


def neg(x):
    return cond(x, bot)


def dn(x):
    return neg(neg(x))


top = neg(bot)


def fold(op, args, unit):
    if not args:
        return unit
    v = args[0]
    for child in args[1:]:
        v = node(op, v, child)
    return v


def conj(*args):
    return fold('&', args, top)


def disj(*args):
    return fold('|', args, bot)


def iff(x, y):
    return conj(cond(x, y), cond(y, x))


def subterms(t):
    seen, todo = set(), [t]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        if len(DAG[n]) == 3:
            todo.extend(DAG[n][1:])
    return sorted(seen)


def atoms(t):
    return {i for i in subterms(t) if DAG[i][0] == 'p'}


def subst(t, replacements):
    """Simultaneous. Never recurse on the inserted terms."""
    vals = {}
    for i in subterms(t):
        d = DAG[i]
        if i in replacements:
            vals[i] = replacements[i]
        elif len(d) == 3:
            vals[i] = node(d[0], vals[d[1]], vals[d[2]])
        else:
            vals[i] = i
    return vals[t]


def rel(t, e):
    return subst(t, {bot: e, **{p: disj(e, p) for p in atoms(t)}})


def guards(c, d, h):
    left, right = neg(c), dn(c)
    e = disj(left, right, cond(right, d))
    return e, disj(e, cond(left, h))


controls = tuple(map(atom, ('c', 'd', 'h')))
E, Z = guards(*controls)


def trans(t):
    return cond(cond(rel(t, E), Z), Z)


# The order D in Section 4 and its characteristic formula.
D = {'r': set('rvz12ab'), 'v': set('vab'), 'z': set('z12ab'),
     '1': set('1ab'), '2': set('2ab'), 'a': {'a'}, 'b': {'b'}}
yes = {p: atom('Y' + p) for p in D}
no = {p: atom('N' + p) for p in D}


def clause(bits):
    pos = conj(*(no[p] for i, p in enumerate(D) if bits[i]))
    out = disj(*(yes[p] for i, p in enumerate(D) if not bits[i]))
    return cond(pos, out)


def order_test(p, q):
    if q in D[p]:
        return cond(conj(yes[p], cond(yes[q], no[q])), no[p])
    return cond(yes[p], no[q])


delta = conj(*(clause(b) for b in product([False, True], repeat=len(D))))
B = cond(conj(delta, conj(*(order_test(p, q) for p, q in product(D, D)))), no['r'])

# The alphabet in Section 8. Index 0 is a term number, not a Boolean.
colors, J = range(4), range(1, 4)
a1, a2, flag, Eq, Op, Out = map(atom, ['a1', 'a2', 'flag', 'Eq', 'Op', 'Out'])
bits = tuple(atom('b' + str(i)) for i in range(1, 5))
special = (a1, a2, *bits, flag, Eq, Op, Out)
labels = (bot, '&', '|', '>', hole, 'ordinary', *special)
assert len(set(labels)) == 16


def code(i, letters):
    return conj(*(b if i & (1 << (len(letters) - 1 - j)) else neg(b)
                  for j, b in enumerate(letters)))


tags = {l: code(i, bits) for i, l in enumerate(labels)}
beta = {i: code(i, (a1, a2)) for i in colors}


def label(t):
    if t in special or t in (bot, hole):
        return t
    return 'ordinary' if DAG[t][0] == 'p' else DAG[t][0]


def triple(t):
    if len(DAG[t]) == 3:
        return (t, *DAG[t][1:])
    return t, t, t


def gamma(indices):
    return dn(disj(*(beta[i] for i in indices)))


def box(indices, p):
    return cond(gamma(indices), p)


def absent(indices):
    return disj(*(gamma([j for j in colors if j != i]) for i in indices))


def demand(p):
    return conj(*(cond(conj(gamma([i]), neg(p)), flag) for i in J))


def relation(b, args):
    antecedent = conj(gamma(J), conj(*(box([i], p) for i, p in zip(J, args))))
    return cond(antecedent, disj(absent(J), b))


def pattern(l, args):
    p = args[0]
    return conj(demand(p), relation(Eq, [p] * 3),
                cond(conj(gamma([1]), p), tags[l]),
                relation(Op, args) if l in ('&', '|', '>') else top)


# Temporary variables and checks in Section 9.
hat = {b: atom('hat_' + DAG[b][1]) for b in special + controls}
store, single, g, ell, u = map(atom, ['k', 's', 'g', 'l', 'u'])
ds = {p: atom('temp_' + DAG[p][1]) for p in [*hat.values(), store]}
E0, Z0 = guards(*(ds[hat[p]] for p in controls))
G, L, U = [tuple(atom('temp_' + key + str(i)) for i in J) for key in 'GLU']
params = tuple(atom('param_' + str(i)) for i in J)
inner = {b: ds[hat[b]] for b in special + controls} | dict(zip(params, U))


def dagger(t):
    return subst(rel(t, E0), inner)


def leaf(l):
    if l == bot:
        return E0
    if l == hole:
        return ds[store]
    if l == 'ordinary':
        return disj(E0, G[0])
    return disj(E0, ds[hat[l]])


M = absent(colors)
outer = {ds[p]: box([0], p) for p in ds}
for variables, p in [(G, g), (L, ell), (U, u)]:
    outer.update({v: box([0, i], p) for i, v in zip(J, variables)})


def read(t):
    return subst(rel(t, M), outer)


def trigger(t):
    return conj(conj(*(box([i], single) for i in J)), t)


checks, rows = [], {}


def row(key, test, pairs):
    assert key not in rows
    rows[key] = pairs
    checks.append(cond(trigger(test), read(conj(*(iff(a, b) for a, b in pairs)))))


for i in (2, 3):
    row(('copy', i), box(J, Eq), [(v[0], v[i - 1]) for v in (G, L, U)])
for l in labels:
    fixed = dagger(pattern(l, params))
    if l in ('&', '|', '>'):
        row(l, conj(box([1], tags[l]), box(J, Op)),
            [(L[0], conj(fixed, L[1], L[2])), (G[0], node(l, G[1], G[2]))])
    else:
        row(l, conj(box([1], tags[l]), box(J, Eq)), [(L[0], fixed), (G[0], leaf(l))])
row('out', box(J, Out), [(ds[store], conj(L[0], dagger(relation(Out, params))))])
final = cond(cond(G[0], Z0), Z0)
last = cond(conj(trigger(box(J, Out)), read(final)), disj(M, box([0], flag)))
Phi = conj(dn(single), *checks, last)
Omega = disj(*(box([i], flag) for i in colors))
template = conj(B, cond(conj(Phi, hole), Omega))


def describe(A):
    """Return the finite lists of marks, descriptions and filled subformulas."""
    if atoms(A).intersection(controls):
        raise ValueError('The template uses a reserved control letter.')
    nodes = subterms(A)
    marks = {t: atom(('mark', A, t)) for t in nodes}
    assert set(marks.values()).isdisjoint(atoms(A) | atoms(Phi) | atoms(Omega))
    desc = {}
    for t in nodes:
        _, left, right = triple(t)
        pd = pattern(label(t), [marks[j] for j in triple(t)])
        desc[t] = pd if len(DAG[t]) != 3 else conj(pd, desc[left], desc[right])
    star = conj(desc[A], relation(Out, [marks[j] for j in triple(A)]))
    bar = {}
    for t in nodes:
        d = DAG[t]
        if t == hole:
            bar[t] = star
        elif len(d) == 3:
            bar[t] = node(d[0], bar[d[1]], bar[d[2]])
        else:
            bar[t] = t
    return marks, desc, star, bar
