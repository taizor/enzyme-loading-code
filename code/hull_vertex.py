"""Distinct vertex polynomials of the hull relaxation (symbolic n, m, W), factored."""
import pickle, itertools, sympy as sp
from univ_coef import W, kap
n, m = sp.symbols('n m', positive=True)
F = pickle.load(open('univ_formulas.pkl', 'rb'))
def rng(x):
    c = str(x)[0] if x != kap else 'k'
    return {'a': (0, n), 'k': (0, n), 'p': (0, n), 'q': (-1, n - 1), 'b': (0, m), 'g': (0, m), 'h': (-1, m - 1)}[c]
V = {}
for idx, (pat, s) in enumerate(F):
    e = sp.sympify(s, locals={'W': W, 'kappa': kap}); xs = sorted(e.free_symbols - {W}, key=str)
    for vals in itertools.product(*[rng(x) for x in xs]):
        g = sp.expand(e.subs(dict(zip(xs, vals))))
        V.setdefault(g, []).append(idx)
print("distinct vertex polynomials:", len(V))
fac = {}
for g, ids in V.items():
    fac[g] = sp.factor(g)
pickle.dump({str(g): (str(fac[g]), ids) for g, ids in V.items()}, open('hull_vertex.pkl', 'wb'))
# classify: product of factors; which factors are not obviously nonnegative (have a negative coefficient after W = a + t)?
t = sp.Symbol('t')
a = m * (n + 2) - 1
hard = []
for g in V:
    _, fl = sp.factor_list(g)
    for f, e in fl:
        fe = sp.Poly(sp.expand(f.subs(W, a + t)), t, n, m)
        if any(c < 0 for c in fe.coeffs()):
            # shift n = 1 + n', m = 1 + m'
            n1, m1 = sp.symbols('n1 m1', nonnegative=True)
            f2 = sp.Poly(sp.expand(f.subs(W, a + t).subs({n: 1 + n1, m: 1 + m1})), t, n1, m1)
            if any(c < 0 for c in f2.coeffs()): hard.append((f, e, g))
hf = {}
for f, e, g in hard: hf.setdefault(f, []).append(g)
print("factors not coefficientwise >= 0 at W = a + t (n, m >= 1):", len(hf))
for f in hf: print("  ", f, "   in", len(hf[f]), "vertex polys")
