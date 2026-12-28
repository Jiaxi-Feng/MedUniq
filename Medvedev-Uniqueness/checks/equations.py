"""Verify the equations by syntactic expansion for the full template B_*."""
import syntax as z


def relativized(t):
    # Compute all relative values directly in topological order.
    out = {}
    for i in z.subterms(t):
        d = z.DAG[i]
        if i == z.bot:
            out[i] = z.E
        elif d[0] == 'p':
            out[i] = z.disj(z.E, i)
        else:
            out[i] = z.node(d[0], out[d[1]], out[d[2]])
    return out


def check():
    A = z.template
    mark, Q, star, bar = z.describe(A)
    nodes = z.subterms(A)
    result, desc = relativized(bar[A]), relativized(star)
    assert len(z.rows) + 2 == 21
    assert sum(map(len, z.rows.values())) == 39
    assert z.atoms(A) == (set(z.special) | set(z.ds) | {z.single, z.g, z.ell, z.u}
                           | set(z.yes.values()) | set(z.no.values()))
    assert z.atoms(star) <= set(z.special) | set(mark.values())
    assert z.hole not in z.subterms(star) + z.subterms(bar[A])
    assert z.hole in nodes and z.hole not in z.subterms(z.Phi)
    assert z.subst(A, {z.hole: star}) == bar[A]
    assert result[bar[A]] == z.rel(bar[A], z.E)
    for b in z.controls:
        try:
            z.describe(z.cond(b, z.hole))
        except ValueError:
            continue
        raise AssertionError('Accepted a reserved letter')

    def evaluate(triple):
        d = {z.ds[z.hat[b]]: b for b in z.special + z.controls}
        d[z.ds[z.store]] = desc[star]
        for i, t in enumerate(triple):
            d.update({z.G[i]: result[bar[t]], z.L[i]: desc[Q[t]], z.U[i]: mark[t]})
        return d

    def verify(key, triple):
        d = evaluate(triple)
        for left, right in z.rows[key]:
            a, b = z.subst(left, d), z.subst(right, d)
            if a != b:
                # An ordinary leaf uses just E v (E v p) = E v p.
                assert key == 'ordinary'
                assert a == z.disj(z.E, triple[0]) and b == z.disj(z.E, a)

    for t in nodes:
        for i in (2, 3):
            verify(('copy', i), (t, t, t))
        verify(z.label(t), z.triple(t))
        # Directly relativize the description clause after putting in the marks.
        args = [mark[x] for x in z.triple(t)]
        d = evaluate(z.triple(t))
        assert z.subst(z.dagger(z.pattern(z.label(t), z.params)), d) == z.rel(
            z.pattern(z.label(t), args), z.E)
    verify('out', z.triple(A))
    d = evaluate(z.triple(A))
    assert z.subst(z.dagger(z.relation(z.Out, z.params)), d) == z.rel(
        z.relation(z.Out, [mark[x] for x in z.triple(A)]), z.E)
    assert z.subst(z.final, d) == z.trans(bar[A])
    print('Checked 21 conjuncts in Phi, 39 equations and', len(nodes),
          'distinct template subformulas for the chosen bracketing.')
    for name, formula in [('B_*', z.B), ('Phi', z.Phi), ('A', A),
                          ('Q_*(A)', star), ('F', bar[A]), ('T(F)', z.trans(bar[A]))]:
        print(name, len(z.subterms(formula)), 'distinct subformulas,',
              len(z.atoms(formula)), 'letters.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    check()
