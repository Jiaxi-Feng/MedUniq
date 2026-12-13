"""Check the two-letter count in finite examples.

Use two different three-element blocks in each color. Interpret all
subformulas on the 32767 nonempty subsets of 15 endpoints. The input
has two letters with arbitrary persistent valuations on M_2. This
checks the transfer of types and the count, never the existence of a
failure of representation. The input list used for counting consists
of the letters themselves.
"""
from itertools import product
from math import comb

k = 15
N = 1 << k
frame = (1 << N) - 2
blocks = [(7 << (3*i)) for i in range(4)]   # index 2*i+s
Z, Y = 1 << 12, 3 << 13
X = Z-1
J = X | Z


def truth_set(pred):
    buf = bytearray(N // 8)
    for t in range(1, N):
        if pred(t):
            buf[t >> 3] |= 1 << (t & 7)
    return int.from_bytes(buf, "little")


step = [(1 << i, truth_set(lambda t: t & (1 << i))) for i in range(k)]
recorded = set()


def rec(bits):
    recorded.add(bits)
    return bits


def imp(a, b):
    bad = a & ~b
    for shift, target in step:
        bad |= (bad << shift) & target
    return rec(frame & ~bad)


def conj(a, b):
    return rec(a & b)


def disj(a, b):
    return rec(a | b)


def equiv(a, b):
    return conj(imp(a, b), imp(b, a))


def neg(a):
    return imp(a, 0)


def block(t):
    return next((i for i, b in enumerate(blocks) if (t & b) == t), None)


def size(t):
    return bin(t).count("1")


def row(t):
    if size(t) == 1:
        return 3
    i = block(t)
    if i is None or size(t) != 2:
        return 0
    return 1 if i < 2 or (t >> (3*i)) == 3 else 2


def table(t, val):
    x, z, y = t & X, bool(t & Z), t >> 13
    if z:
        if y:
            return 0
        if not x:
            return 3
        return 2 if row(x) == 3 and block(x) % 2 == 0 else 0
    if not x:
        return 1
    if not y:
        return row(x)
    return int(row(x) == 3 or (row(x) == 1 and y in val[block(x)//2]))


def label(i, a, b, bottom):
    # Relativized missing-row tests. On a block the first label
    # requires rows 00 and 01 and excludes 10. The second requires
    # 00, 01 and 10. Both exclude mixed pairs from different blocks.
    m00 = disj(a, b)
    m01, m10, m11 = imp(b, a), imp(a, b), imp(conj(a, b), bottom)
    exclude = imp(conj(m01, m10), disj(m00, m11))
    return ((conj(exclude, m10), disj(m00, m01)) if i == 0
            else (exclude, disj(disj(m00, m01), m10)))


def types_and_ranges():
    rows = [0]*N
    for i, f in enumerate(recorded):
        data = f.to_bytes(N // 8, "little")
        for t in range(1, N):
            rows[t] |= ((data[t >> 3] >> (t & 7)) & 1) << i
    codes = {r: 1 << i for i, r in enumerate(set(rows[1:]))}
    ranges = [0] + [codes[r] for r in rows[1:]]
    for i in range(k):
        b = 1 << i
        for t in range(1, N):
            if t & b:
                ranges[t] |= ranges[t ^ b]
    return rows, ranges


def count(xs):
    s = set(xs)
    root = max(s, key=size)
    assert all((x | root) == root for x in s)
    s.remove(root)
    maximal = []
    for x in sorted(s, key=size, reverse=True):
        if all(x & ~y for y in maximal):
            maximal.append(x)
    return len(maximal)


nonfull = {}


def check(val):
    recorded.clear()
    rec(0)
    p = rec(truth_set(lambda t: table(t, val) & 2))
    q = rec(truth_set(lambda t: table(t, val) & 1))
    ST, SY = neg(neg(p)), neg(p)
    O0 = disj(ST, SY)
    U = lambda a: imp(ST, a)
    B = U(conj(p, q))
    assert imp(B, disj(q, imp(q, O0))) == frame
    LX, LZ = imp(conj(B, imp(q, O0)), O0), imp(conj(B, q), O0)
    O = disj(disj(ST, LX), LZ)
    prime = lambda a: imp(LX, disj(O0, U(a)))
    B1, H0 = prime(conj(p, q)), U(p)
    H1 = imp(H0, O)
    assert imp(B1, disj(H0, H1)) == frame
    L = [imp(conj(B1, h), O) for h in [H1, H0]]
    D = imp(conj(LX, U(q)), disj(q, O0))
    G, tests = O, []
    for i in range(2):
        a, c = label(i, U(p), U(q), U(0))
        Q = disj(prime(c), O)
        for s in (0, 1):
            P = conj(L[s], prime(a))
            g, r = imp(P, Q), imp(P, disj(Q, D))
            required = blocks[2*i+s] | Z
            witness = truth_set(lambda t: bool(t & Y) and t & required == required)
            assert g == frame ^ witness
            assert r == frame ^ (witness & truth_set(lambda t: (t >> 13) not in val[i]))
            tests.append(r)
            G = disj(G, g)
    assert G == frame ^ truth_set(lambda t: (t & J) == J and bool(t & Y))
    assert neg(neg(q)) == frame
    for i in range(2):
        assert equiv(disj(G, tests[2*i]), disj(G, tests[2*i+1])) == frame
    # Also test a translated implication independently of the count.
    a, b = G | tests[0], G | tests[2]
    old_records = recorded.copy()
    expected = {v for v in (1, 2, 3) if not any(
        (v & w) == w for w in val[0]-val[1])}
    assert imp(a, b) == G | truth_set(lambda t: t >> 13 in expected)
    recorded.clear()
    recorded.update(old_records)
    # Use fixed syntax positions across valuations for nonfull tests.
    signatures = [0]*N
    for i, f in enumerate([p, q, ST, SY, O0, B, LX, LZ, O, B1, H0, H1,
                           L[0], L[1], D, G, *tests]):
        data = f.to_bytes(N//8, "little")
        for t in range(1, N):
            signatures[t] |= ((data[t >> 3] >> (t & 7)) & 1) << i
    inp = [None] + [tuple(w in d for d in val) for w in (1, 2, 3)]
    for t in range(1, N):
        if t & J != J or t & Y == 0:
            key = (t & J, inp[t >> 13])
            assert nonfull.setdefault(key, signatures[t]) == signatures[t]
    _, out = types_and_ranges()
    v = [0] + [1 << (2*r[0]+r[1]) for r in inp[1:]]
    v[3] |= v[1] | v[2]
    for i, j in product([1, 2, 3], repeat=2):
        assert bool(v[i] & ~v[j]) == bool(out[J | i << 13] & ~out[J | j << 13])
    gain = count(out[1:]) - count(v[1:])
    assert gain >= 4
    return gain


def model_bound(number):
    if number <= 4:
        return 6
    previous = 4
    while comb(previous, previous//2) < number:
        previous += 1
    return (previous//2) * model_bound(previous) + 1


def check_blocks(m, d, letters):
    """Check the incidence conditions in Section 7 without enumerating
    all subsets of the large sets of endpoints.
    """
    n = (1 << m) - (1 << d) - 1
    total = [n//2, n-n//2]
    sizes = [[(num + i)//letters for i in range(letters)] for num in total]
    length = (max(map(max, sizes)) - 1).bit_length()
    seeds = 2 * (2*length - 1).bit_length() + 4
    assert comb(seeds, seeds//2) >= 2*length
    height_bound = (seeds//2) * model_bound(2*letters+seeds) + 1
    # The first half of words have even parity. Bit j of a mask
    # indicates membership in the jth auxiliary block of that color.
    words = sorted(range(1 << length), key=lambda x: size(x) % 2)
    codes = [sum(1 << (2*j + ((x >> j) & 1)) for j in range(length)) for x in words]
    assert len(set(codes)) == len(words)
    assert all(size(c) == length for c in codes)
    minimum = 1 << (length-3)
    assert minimum > height_bound + 2*letters + 4*length
    signatures = set()
    for color in range(2):
        blocks = [bytearray((total[color]+7)//8) for _ in range(letters+2*length)]
        endpoint = 0
        for i, num in enumerate(sizes[color]):
            assert num >= 1 << (length-1)
            for code in codes[:num]:
                signatures.add((color, i, code))
                mask = (1 << i) | (code << letters)
                while mask:
                    index = (mask & -mask).bit_length()-1
                    blocks[index][endpoint//8] |= 1 << (endpoint % 8)
                    mask &= mask-1
                endpoint += 1
        assert endpoint == total[color]
        bits = [int.from_bytes(row, "little") for row in blocks]
        for i, j in product(range(len(bits)), repeat=2):
            if i != j:
                assert size(bits[i] & ~bits[j]) >= minimum
    assert len(signatures) == n
    return n


if __name__ == "__main__":
    choices = [set(), {1}, {2}, {1, 2}, {1, 2, 3}]
    gains = [check(v) for v in product(choices, repeat=2)]
    print("Valuations:", len(gains), "points:", len(gains)*(N-1),
          "minimum / maximum increase:", min(gains), max(gains))
    for parameters, old, names in [(15, 1, 2), (16, 3, 3), (17, 7, 4)]:
        unique = check_blocks(parameters, old, names)
        print("Parameter letters:", parameters, "distinct deletion patterns:", unique)
