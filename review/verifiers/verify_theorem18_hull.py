"""Independent verifier of the last step of the safe side of Theorem 18 (two cycles sharing a phosphatase).

Input: the 120 universal coefficient formulas (data/supp_S1_universal_formulas.csv; each is affine in every
position variable) and the table of their hull vertex values (data/supp_S2_hull_vertex_values.csv).
Checks, with SymPy only (nothing from code/):
  1. every formula has degree <= 1 in each position variable (a, p, q, b, g, h, kappa, with an index when one kind
     occurs twice), so on a box of positions its
     minimum is taken at a vertex;
  2. the vertex values of all formulas on the position box of the hull lemma (a, kappa, p in [0, n]; q in [-1, n-1];
     b, g in [0, m]; h in [-1, m-1]) are exactly the 179 polynomials of the table;
  3. every vertex value g(n, m, W) is >= 0 for all n, m >= 1 and all W >= W_c = max(a, W_rr), a = m(n + 2) - 1,
     W_rr the largest root of c_rr = W^2 - (n-1)(m+2) W - (2n-1)(m+1), by one of three certificates:
       (A) g(a + t) has nonnegative coefficients in (t, n - 1, m - 1);
       (B) g(w0 + s) has nonnegative coefficients in (s, n - 1, m - 1), with w0 = (n-1)(m+1) < W_rr (checked:
           -c_rr(w0) has nonnegative coefficients and a positive constant in (n - 1, m - 1));
       (C) g = c_rr * u + v with u, v polynomials whose values at W = w0 + s have nonnegative coefficients
           (then g >= 0 wherever c_rr >= 0 and W >= w0, which holds for W >= W_rr).
The certificate of each row is found here, not read from the table's text column.
Usage: python3 verifiers/verify_theorem18_hull.py   (from review/)
"""
import csv, itertools, os, sys
import sympy as sp

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(HERE, '..', 'data')
n, m, W, t, s_, N, M = sp.symbols('n m W t s N M')
POS = {s: sp.Symbol(s) for s in ('a', 'p', 'q', 'b', 'g', 'h', 'kappa')}
RNG = {'a': (0, n), 'kappa': (0, n), 'p': (0, n), 'q': (-1, n - 1), 'b': (0, m), 'g': (0, m), 'h': (-1, m - 1)}
A_ = m * (n + 2) - 1
CRR = W ** 2 - (n - 1) * (m + 2) * W - (2 * n - 1) * (m + 1)
W0 = (n - 1) * (m + 1)


def nonneg(expr, *gens):
    P = sp.Poly(sp.expand(expr.subs({n: N + 1, m: M + 1})), *gens, N, M)
    return all(c >= 0 for c in P.coeffs())


def main():
    rows = list(csv.reader(open(os.path.join(DATA, 'supp_S1_universal_formulas.csv'))))[1:]
    assert len(rows) == 120, len(rows)
    loc = dict(POS, n=n, m=m, W=W)
    V = set()
    for _, mono, coef in rows:
        e = sp.expand(sp.sympify(coef.replace('^', '**'), locals=loc))
        xs = sorted(e.free_symbols - {n, m, W}, key=str)
        kind = lambda x: 'kappa' if x.name == 'kappa' else x.name[0]      # b1, g1, ...: positions of the same kind
        assert all(kind(x) in RNG for x in xs), xs
        assert all(sp.degree(e, x) <= 1 for x in xs), f'formula {coef} not affine in each position'
        for vals in itertools.product(*[RNG[kind(x)] for x in xs]):
            V.add(sp.expand(e.subs(dict(zip(xs, vals)))))
    tab = list(csv.reader(open(os.path.join(DATA, 'supp_S2_hull_vertex_values.csv'))))[1:]
    T = set(sp.expand(sp.sympify(r[0].replace('^', '**'), locals={'n': n, 'm': m, 'W': W})) for r in tab)
    assert V == T, f'vertex values differ from the table: {len(V - T)} missing from it, {len(T - V)} extra'
    # w0 < W_rr
    assert nonneg(-CRR.subs(W, W0)) and sp.expand(-CRR.subs(W, W0)).subs({n: 1, m: 1}) > 0
    cnt = {'A': 0, 'B': 0, 'C': 0}
    for g in V:
        if nonneg(g.subs(W, A_ + t), t):
            cnt['A'] += 1; continue
        if nonneg(g.subs(W, W0 + s_), s_):
            cnt['B'] += 1; continue
        u, v = sp.div(sp.Poly(g, W), sp.Poly(CRR, W))
        u, v = u.as_expr(), v.as_expr()
        assert sp.expand(g - (CRR * u + v)) == 0
        if nonneg(u.subs(W, W0 + s_), s_) and nonneg(v.subs(W, W0 + s_), s_):
            cnt['C'] += 1; continue
        sys.exit(f'no certificate for the vertex value {sp.factor(g)}')
    print(f'  {len(rows)} formulas, affine in each position; {len(V)} vertex values, equal to the table;'
          f' certificates A {cnt["A"]}, B {cnt["B"]}, C {cnt["C"]}')
    print('VERIFIED: Theorem 18, hull step: every vertex value is >= 0 at every W >= max(a, W_rr)')


if __name__ == '__main__':
    main()
