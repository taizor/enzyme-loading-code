"""Lemma 6: P0 and P1 are the two parts of the upstream polynomial split by the free concentration x_y.
For an upstream single or dual cycle with output y, G is its Jacobian with the conservation-law rows replaced
(Lemma 2), P1 is the cofactor of the entry (law of y, column y) and P0 = det G with that entry set to 0.  With
f = prod(x) det G, a polynomial of degree 1 in x_y, the script checks in exact rational arithmetic, for random positive
one-way fluxes and at random rational points x, that f is affine in x_y (three values), that prod(x) P0 equals f at
x_y = 0 and that prod(x) P1 equals x_y times the slope of f in x_y.  So P0 and P1 are, up to the
common factor prod(x), sub-sums of the monomials of f: every coefficient of either has the sign of the corresponding
coefficient of f, and a certificate of f coefficient by coefficient (after the loading substitution, which does not
mix monomials with and without x_y apart from replacing x_y itself) certifies P0 and P1 separately."""
import sympy as sp, random
def check(levels, seed):
    random.seed(seed); R = lambda: sp.Rational(random.randint(1, 9), random.randint(1, 9))
    forms = ["A0", "A1", "A2"][:levels + 1]
    sp_ = ["E", "F"] + forms + [f"E:{forms[i]}" for i in range(levels)] + [f"F:{forms[i + 1]}" for i in range(levels)]
    x = {s: sp.Symbol("x_" + s.replace(":", "_"), positive=True) for s in sp_}; idx = {s: i for i, s in enumerate(sp_)}
    rx = []
    for i in range(levels):
        a, b = forms[i], forms[i + 1]
        rx += [([a, "E"], [f"E:{a}"]), ([f"E:{a}"], [b, "E"]), ([b, "F"], [f"F:{b}"]), ([f"F:{b}"], [a, "F"])]
    N = len(sp_); S = sp.zeros(N, len(rx)); J = sp.zeros(N, N)
    for k, (r, p) in enumerate(rx):
        for s in r: S[idx[s], k] -= 1
        for s in p: S[idx[s], k] += 1
        fk, bk = R(), R()
        for s in r: J[:, idx[s]] += S[:, k] * fk / x[s]
        for s in p: J[:, idx[s]] -= S[:, k] * bk / x[s]
    laws = {"E": [s for s in sp_ if s.startswith("E")], "F": [s for s in sp_ if s.startswith("F")], forms[0]: [s for s in sp_ if s not in ("E", "F")]}
    G = J.copy(); rows = {"E": idx["E"], "F": idx["F"], forms[0]: idx[forms[0]]}
    for L, mem in laws.items(): G[rows[L], :] = sp.Matrix([[1 if s in mem else 0 for s in sp_]])
    y = forms[-1]; l, c = rows[forms[0]], idx[y]
    xs = list(x.values()); xy = x[y]; ok = True
    for _ in range(4):
        pt = {v: R() for v in xs}
        def g(val):
            q = dict(pt); q[xy] = val; Gq = G.subs(q); return sp.prod(q.values()) * Gq.det(method="bareiss"), Gq
        g1, G1 = g(sp.Integer(1)); g2, _ = g(sp.Integer(2)); g3, _ = g(sp.Integer(3))
        slope = g2 - g1; f0 = g1 - slope
        ok &= (g3 - g2 == slope)                                   # affine in x_y
        G0 = G1.copy(); G0[l, c] = 0
        pxy1 = sp.prod({**pt, xy: sp.Integer(1)}.values())         # prod(x) at x_y = 1
        ok &= sp.simplify(pxy1 * G0.det(method="bareiss") - f0) == 0
        ok &= sp.simplify(pxy1 * G1.cofactor(l, c) - slope) == 0
    return ok
allok = True
for name, lev in [("single cycle, y = A1", 1), ("dual cycle, y = A2", 2)]:
    for seed in (1, 2, 3):
        ok = check(lev, seed); allok &= ok
        print(f"{name}, fluxes seed {seed}: split identity {'holds' if ok else 'FAILS'} at 4 random points", flush=True)
print("ALL OK" if allok else "FAILED")
