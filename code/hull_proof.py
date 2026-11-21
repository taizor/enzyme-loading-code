"""Human-readable safe side of Theorem 13 — complete exact check (replaces the configuration/LP route).

Lemma U (universal formulas): coefficient of a concentration monomial = universal polynomial (univ_formulas.pkl, 120 nonzero).
  (i)  translation invariant in the upstream positions {a, p, q, kappa} and, separately, in the downstream ones {b, g, h}
       (column operations col_delta += c col_uA, resp. += c D2 (x) col_uB, determinant 1);
  (ii) affine in every position variable (incl. kappa).                                 -> checked below for all 120.
Lemma H (hull): upstream nodes, kappa and E1-complex positions lie in an interval I_A of length <= n_up, and q + 1 in I_A
  for every P-complex; downstream b, g in I_B of length <= n_down and h + 1 in I_B.  (|Delta| <= 1 per rung; p and q + 1
  lie between the end nodes of their rung.)
=> each formula >= its minimum over the independent box a, kappa, p in [0, n], q in [-1, n-1], b, g in [0, m], h in [-1, m-1],
   attained at a vertex.  Vertex values: polynomials g(n, m, W).
Claim: every vertex value is >= 0 at W_c = max(a, W_rr), a = m(n+2) - 1, for all n, m >= 1:
   171 of 179 have nonnegative coefficients after W = a + t, n = 1 + n1, m = 1 + m1;
   the other 8 are (up to positive factors W, W + 1, 2W) one of
     W - (n-1)(m+1)          [ <= W_c because W_rr > B = (n-1)(m+2) ]
     W - (2n-1)              [ <= W_c: n = 1 -> a >= 2; n >= 2 -> W_rr > B >= 3(n-1) >= 2n-1 ]
     c_rr(W) + k(W + 1) with k in {0, n, n + m}   (n(W+1) - ... checked as identities)   [ c_rr(W_c) >= 0 ]."""
import pickle, itertools, sympy as sp
from univ_coef import W, kap
n, m, t, n1, m1, c1, c2 = sp.symbols('n m t n1 m1 c1 c2')
F = pickle.load(open('univ_formulas.pkl', 'rb'))
B = (n - 1) * (m + 2); C = (2 * n - 1) * (m + 1); a = m * (n + 2) - 1
crr = W ** 2 - B * W - C
def kind(x): return 'k' if x == kap else str(x)[0]
RNG = {'a': (0, n), 'k': (0, n), 'p': (0, n), 'q': (-1, n - 1), 'b': (0, m), 'g': (0, m), 'h': (-1, m - 1)}
inv = aff = 0; V = {}
for idx, (pat, s) in enumerate(F):
    e = sp.sympify(s, locals={'W': W, 'kappa': kap}); xs = sorted(e.free_symbols - {W}, key=str)
    up = [x for x in xs if kind(x) in 'akpq']; dn = [x for x in xs if kind(x) in 'bgh']
    inv += sp.expand(e.subs({**{x: x + c1 for x in up}, **{x: x + c2 for x in dn}}, simultaneous=True) - e) == 0
    aff += (not xs) or all(d <= 1 for mon in sp.Poly(e, *xs).monoms() for d in mon)
    for vals in itertools.product(*[RNG[kind(x)] for x in xs]):
        V.setdefault(sp.expand(e.subs(dict(zip(xs, vals)))), set()).add(idx)
print(f"Lemma U: {len(F)} formulas; translation invariant per chain: {inv}; affine in every position: {aff}")
print(f"hull vertex values: {len(V)} distinct polynomials in (n, m, W)")
rest = []
for g in V:
    P = sp.Poly(sp.expand(g.subs(W, a + t).subs({n: 1 + n1, m: 1 + m1})), t, n1, m1)
    if any(c < 0 for c in P.coeffs()): rest.append(g)
print(f"settled by W >= a (coefficientwise, n, m >= 1): {len(V) - len(rest)}; remaining: {len(rest)}")
lin1 = W - (n - 1) * (m + 1); lin2 = W - (2 * n - 1)
ok = 0
for g in rest:
    found = None
    for pos in (1, W, W + 1, 2 * W):
        for core, name in ((lin1, 'W - (n-1)(m+1)'), (lin2, 'W - (2n-1)'), (crr, 'c_rr'), (crr + n * (W + 1), 'c_rr + n(W+1)'),
                           (crr + (n + m) * (W + 1), 'c_rr + (n+m)(W+1)')):
            if sp.expand(g - pos * core) == 0: found = (pos, name)
    print("  ", sp.factor(g), " =", f"{found[0]} * [{found[1]}]" if found else "UNMATCHED", "  formulas", sorted(V[g]))
    ok += found is not None
# the three facts
print("facts: B - (n-1)(m+1) =", sp.factor(B - (n - 1) * (m + 1)), "; c_rr(B) = -C < 0:", sp.expand(crr.subs(W, B) + C) == 0,
      "; B - (2n-1) at m = 1:", sp.expand((B - (2 * n - 1)).subs(m, 1)))
print("ALL VERTEX VALUES >= 0 AT W_c:", ok == len(rest))
