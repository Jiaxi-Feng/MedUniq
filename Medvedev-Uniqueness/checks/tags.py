"""Independent checks of the labels in Sections 8-10.

Run with Python 3.9 or later. The old and new formulas need not have
the same truth value. We test the conditions actually used in the two
constructions, including a direct evaluation on a restricted order.
"""
from itertools import product
import syntax as z
from models import Simplex


def upsets(frame):
    # Enumerate persistent assignments directly by the subteam relation.
    def persistent(u):
        for a in range(1, frame.root + 1):
            if frame.holds(u, a):
                if any(not frame.holds(u, b)
                       for b in range(1, a + 1) if b & a == b):
                    return False
        return True
    return [u for u in range(0, frame.all + 1, 2) if persistent(u)]


def alphabet():
    # Read the printed table by rows. Check even the four bit letters.
    b1, b2, b3, b4 = z.bits
    table = ((z.bot, '&', '|', '>'),
             (z.hole, 'ordinary', z.a1, z.a2),
             (b1, b2, b3, b4),
             (z.flag, z.Eq, z.Op, z.Out))
    labels = tuple(l for row in table for l in row)
    assert len(set(labels)) == 16 and labels == z.labels
    assert all(z.label(b) == b for b in z.special)
    assert set(labels) - {'&', '|', '>'} == set(z.special) | {
        z.bot, z.hole, 'ordinary'}
    assert set(z.rows) == set(labels) | {('copy', 2), ('copy', 3), 'out'}
    for i in [2, 3]:
        assert z.rows['copy', i] == [(v[0], v[i - 1]) for v in (z.G, z.L, z.U)]
    assert sum(len(row) for row in z.rows.values()) == 39
    assert z.Phi == z.conj(z.dn(z.single), *z.checks, z.last)
    assert len(z.checks) + 2 == 21
    assert all(2**k < 12 + k for k in range(4))
    assert 2**4 == 12 + 4
    print("Checked 16 codes, 13 leaves, 19 table implications, 39 equations and 21 conjuncts.")
    return labels


def check_markers(labels):
    # Give the three vertices colors 1, 2, 3. Leave the four tag letters
    # arbitrary, including values not determined by singleton values.
    F = Simplex(3)
    up = upsets(F)
    assert len(up) == 19
    tags = tuple(z.tags[l] for l in labels)
    probes = tuple(z.box([1], t) for t in tags)
    nodes = sorted(set().union(*(z.subterms(q) for q in probes)))
    v = {z.bot: 0, z.a1: F.without[0], z.a2: F.without[1]}
    operations = [(q, *z.DAG[q]) for q in nodes if len(z.DAG[q]) == 3]
    singles = (1, 2, 4)
    singleton_mask = sum(1 << k for k in singles)
    # Position 1 has no vertex on teams omitting the first vertex.
    vacuous = F.without[0]
    count = undecided = 0
    for bits in product(up, repeat=4):
        count += 1
        v.update(zip(z.bits, bits))
        for p, op, left, right in operations:
            a, b = v[left], v[right]
            v[p] = a & b if op == '&' else a | b if op == '|' else F.imp(a, b)
        covered = 0
        for tag, probe in zip(tags, probes):
            assert not covered & v[tag]
            covered |= v[tag]
            assert v[probe] == (F.all if F.holds(v[tag], 1) else vacuous)
        assert covered & singleton_mask == singleton_mask
        undecided += not F.holds(covered, F.root)
        for k in singles:
            code = sum(2**(3-i) for i, bit in enumerate(bits) if F.holds(bit, k))
            assert F.holds(v[tags[code]], k)
    assert count == 19**4 and 0 < undecided < count
    print("Checked all", count, "persistent 4-bit valuations on three vertices.")
    print("No tag at the full team in", undecided, "cases. Every singleton has one.")

    # The all-color guard of the earlier draft and the redundant copy test.
    guard = z.gamma(z.colors)
    for a, b in product(up, repeat=2):
        assert F.calculate({z.a1: a, z.a2: b}, guard)[guard] == F.all
    self_check = z.conj(*(z.iff(x[0], x[0]) for x in (z.G, z.L, z.U)))
    for triple in product(up, repeat=3):
        assign = dict(zip((z.G[0], z.L[0], z.U[0]), triple))
        assert F.calculate(assign, self_check)[self_check] == F.all
    print("Checked the all-color guard on", len(up)**2, "assignments and",
          "the self-comparisons on", len(up)**3, "triples of truth sets.")


def check_data(labels):
    # Let the truth set of E_0 be an arbitrary upset. Compute each dagger
    # tag in the whole frame and compare with intuitionistic evaluation
    # on just the points omitting E_0. This includes nonsingleton points.
    F = Simplex(2)
    up = upsets(F)
    assert len(up) == 5
    e = z.atom('arbitrary_E_0')
    tags = tuple(z.subst(z.dagger(z.tags[l]), {z.E0: e}) for l in labels)
    hats = tuple(z.ds[z.hat[b]] for b in z.bits)
    count = 0
    for mask, *bits in product(up, repeat=5):
        count += 1
        values = F.calculate({e: mask, **dict(zip(hats, bits))}, *tags)
        free = [t for t in range(1, F.root+1) if not F.holds(mask, t)]
        for i, p in enumerate(tags):
            code = format(i, '04b')
            expected = mask
            for t in free:
                larger = [s for s in free if t & s == s]
                if all(F.holds(bit, t) if digit == '1'
                       else all(not F.holds(bit, s) for s in larger)
                       for digit, bit in zip(code, bits)):
                    expected |= 1 << t
            assert values[p] == expected
    print("Checked all 16 relativized tags in", count,
          "two-vertex valuations of E_0 and the four data letters.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    labels = alphabet()
    check_markers(labels)
    check_data(labels)
