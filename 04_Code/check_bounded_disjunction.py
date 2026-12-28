"""Finite component checks for bounded-disjunction.tex (Python >= 3.10).

Run with python check_bounded_disjunction.py, without -O. No packages needed.
This checks the graph parameters, labelled orders, diagram terms, simplex
covers, and the two links in small cases. It does not construct the enormous
graph-valued simplices, quantify over logics, or decide the ML problem.
"""
from itertools import combinations, product
from functools import lru_cache


def graph_checks(k):
    L = 2**k
    h, d, b = 2*L, 2*L+3, 2*L+6
    jumps = [b << j for j in range(h+1)]
    D = {1, 2, *jumps}
    n0 = 2*max(D)+1
    for n in (n0, n0+1, n0+13):
        assert len(D) == d and n > 2*d and n-d > h+2
        assert len({(x-y) % n for x in D for y in D if x != y}) == d*(d-1)
        for t in range(1, h+2):
            seen = {('R', 0), ('R', t)}
            for m in jumps:
                path = [('R', 0), ('T', m)]
                for s in range(t):
                    path += [('R', (m+s-1) % n), ('T', (m+s+1) % n)]
                path.append(('R', t))
                for left, right in zip(path, path[1:]):
                    row, col = sorted((left, right))
                    assert row[0] == 'R' and col[0] == 'T'
                    assert (col[1]-row[1]) % n in D
                for vertex in path[1:-1]:
                    assert vertex not in seen
                    seen.add(vertex)
    print(f'k={k}, smallest n={n0}, d={d}: directed differences and disjoint paths OK')


def bits(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length()-1
        mask ^= u


class Order:
    def __init__(self, j):
        # Numbers are in reverse topological order. Each list gives covers.
        self.j = j
        covers = [(), (0,), (0,), (1,), (2,), (1, 2)]
        for _ in range(j):
            k = len(covers)
            covers.extend(combinations(range(k-3, k), 2))
        covers.append(tuple(range(len(covers)-3, len(covers))))
        self.n = len(covers)
        self.one = (1 << self.n)-1
        self.root = self.n-1
        self.p, self.q = 3, 5
        self.cones = []
        self.upsets = {0}
        for x, above in enumerate(covers):
            u = 0
            for y in above:
                u |= self.cones[y]
            self.cones.append(u | (1 << x))
            self.upsets |= {s | (1 << x) for s in self.upsets if s & u == u}
        assert self.cones[-1] == self.one
        assert self.p in self.upsets and self.q in self.upsets

    @lru_cache(None)
    def complement_of_downset(self, bad):
        return sum(1 << x for x, cone in enumerate(self.cones) if not cone & bad)

    def implication(self, a, b):
        return self.complement_of_downset(a & ~b)

    def table(self, a, b):
        return (a & b, a | b, self.implication(a, b))

    def terms(self):
        # Each new node is a table index and references earlier terms.
        nodes = {0: (), self.one: (), self.p: (), self.q: ()}
        queue = list(nodes)
        def add(op, a, b):
            x = self.table(a, b)[op]
            if x not in nodes:
                nodes[x] = (op, a, b)
                queue.append(x)
        for i, a in enumerate(queue):
            for b in queue[:i+1]:
                for op in range(3):
                    add(op, a, b)
                add(2, b, a)
        assert set(nodes) == self.upsets
        return nodes

    def diagram_test(self, target, terms):
        value = {0: 0, self.one: target.one, self.p: target.p, self.q: target.q}
        for x, node in terms.items():
            if node:
                op, a, b = node
                value[x] = target.table(value[a], value[b])[op]
        kappa = value[self.one ^ (1 << self.root)]
        bad = 0
        # The condition delta is precisely that all table equalities
        # hold at every point above the test point.
        for a, b in product(terms, repeat=2):
            for w, v in zip(self.table(a, b), target.table(value[a], value[b])):
                bad |= value[w] ^ v
        delta = target.complement_of_downset(bad)
        assert delta & ~kappa == (1 << target.root if self.j == target.j else 0)

    def simplex_test(self):
        # Vertex 0 and vertex root are the two spare vertices.
        def image(team):
            omitted = self.one ^ team
            if not omitted:
                return self.root
            if omitted & ((1 << self.root) | 1):
                return 0
            chain = list(bits(omitted))
            if any(not self.cones[y] & (1 << x) for x, y in zip(chain, chain[1:])):
                return 0
            return chain[0]
        reached = [0] * (self.one+1)
        has_large_q = [False] * (self.one+1)
        for team in range(1, self.one+1):
            point = image(team)
            reached[team] = 1 << point
            has_large_q[team] = bool(self.q & (1 << point)) and team.bit_count() > 1
            if team.bit_count() == 1:
                assert point == 0
            for v in bits(team):
                sub = team ^ (1 << v)
                reached[team] |= reached[sub]
                has_large_q[team] |= has_large_q[sub]
            assert reached[team] == self.cones[point]
            if point == self.root:
                assert has_large_q[team]
        return self.one


def links(n):
    # At a root marker for label i there are exactly two nonempty
    # q-true shapes relevant to the links: singles and larger teams.
    # Every row/column submask is tested against both shapes.
    choices = range(1, 1 << n)
    sub = {s: [t for t in choices if (t & s) == t] for s in choices}
    count = 0
    for i, mask in product(range(n), choices):
        first = second = True
        for part, size in product(sub[mask], [1, 2]):
            q_rows = part.bit_count() == 1
            q_union_1 = part == (1 << i)
            q_union_2 = size == 1 or part == (1 << i)
            first &= not q_rows or q_union_1
            second &= q_union_2
        assert first == second == (mask == (1 << i))
        count += 1
    print(f'{n} labels: both links on {count} nonempty mask/label pairs OK')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for k in range(2, 6):
        graph_checks(k)
    orders = [Order(j) for j in range(1, 9)]
    for source in orders:
        terms = source.terms()
        for target in orders:
            source.diagram_test(target, terms)
        cover = source.simplex_test() if source.j <= 3 else 'skipped'
        print(f'P_{source.j}: {source.n} points, {len(terms)} generated upsets, '
              f'{len(orders)} diagram tests OK, simplex teams checked: {cover}')
    links(8)
    print('All listed finite checks passed.')


if __name__ == '__main__':
    main()
