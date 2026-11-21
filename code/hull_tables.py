"""Supplementary tables for Theorem 13: S1 = the 120 universal formulas; S2 = the 179 hull vertex values with their proof."""
import pickle, itertools, csv, sympy as sp
from univ_coef import W, kap
n, m, t, n1, m1 = sp.symbols('n m t n1 m1')
F = pickle.load(open('univ_formulas.pkl', 'rb'))
NAME = {'A': 'A', 'EA': 'E1:A', 'PA': 'P:A', 'B': 'B', 'KB': 'K:B', 'PB': 'P:B', 'u1': 'u_E1', 'uP': 'u_P', 'uK': 'u_K'}
POS = {'a': 'A', 'p': 'E1:A', 'q': 'P:A', 'b': 'B', 'g': 'K:B', 'h': 'P:B'}
def kind(x): return 'k' if x == kap else str(x)[0]
RNG = {'a': (0, n), 'k': (0, n), 'p': (0, n), 'q': (-1, n - 1), 'b': (0, m), 'g': (0, m), 'h': (-1, m - 1)}
B = (n - 1) * (m + 2); C = (2 * n - 1) * (m + 1); a = m * (n + 2) - 1; crr = W ** 2 - B * W - C
V = {}
with open('supp_S1_universal_formulas.csv', 'w', newline='') as f:
    wr = csv.writer(f); wr.writerow(['id', 'monomial', 'coefficient (positions: a,p,q,b,g,h by species; kappa = position of K)'])
    for i, (pat, s) in enumerate(F):
        mono = ' '.join(NAME[v] if isinstance(v, str) else f"[{NAME[v[0]]}]{v[1]}" for v in pat)
        e = sp.sympify(s, locals={'W': W, 'kappa': kap})
        wr.writerow([i, mono, str(sp.factor(e)).replace('**', '^')])
        xs = sorted(e.free_symbols - {W}, key=str)
        for vals in itertools.product(*[RNG[kind(x)] for x in xs]):
            V.setdefault(sp.expand(e.subs(dict(zip(xs, vals)))), set()).add(i)
with open('supp_S2_hull_vertex_values.csv', 'w', newline='') as f:
    wr = csv.writer(f); wr.writerow(['vertex value g(n, m, W)', 'formulas', 'why g >= 0 at W_c = max(a, W_rr)'])
    rows = []
    for g, ids in V.items():
        P = sp.Poly(sp.expand(g.subs(W, a + t).subs({n: 1 + n1, m: 1 + m1})), t, n1, m1)
        if all(c >= 0 for c in P.coeffs()): why = 'nonnegative coefficients in (t, n-1, m-1) with W = a + t'
        else:
            why = None
            for pos in (1, W, W + 1, 2 * W):
                for core, nm in ((W - (n - 1) * (m + 1), 'W >= B > (n-1)(m+1)'), (W - (2 * n - 1), 'W_c >= 2n - 1'),
                                 (crr, 'c_rr(W_c) >= 0'), (crr + n * (W + 1), 'c_rr + n(W+1) > c_rr >= 0'),
                                 (crr + (n + m) * (W + 1), 'c_rr + (n+m)(W+1) > c_rr >= 0')):
                    if sp.expand(g - pos * core) == 0: why = f"= {pos} * ({sp.factor(core)}); {nm}"
            assert why
        rows.append((str(sp.factor(g)).replace('**', '^'), ' '.join(map(str, sorted(ids))), why))
    for r in sorted(rows, key=lambda r: (not r[2].startswith('='), r[0])): wr.writerow(r)
print("S1:", len(F), "rows; S2:", len(V), "rows")
