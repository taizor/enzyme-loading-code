"""Classify the 179 hull vertex polynomials g(n, m, W):
 A: coefficientwise >= 0 after W = a + t, n = 1 + n1, m = 1 + m1  (=> g >= 0 for W >= a, all sizes);
 else listed for a separate argument."""
import pickle, sympy as sp
n, m, W, t = sp.symbols('n m W t'); n1, m1 = sp.symbols('n1 m1')
V = pickle.load(open('hull_vertex.pkl', 'rb'))
a = m * (n + 2) - 1
rest = []
for gs, (fs, ids) in V.items():
    g = sp.sympify(gs, locals={'n': n, 'm': m, 'W': W})
    P = sp.Poly(sp.expand(g.subs(W, a + t).subs({n: 1 + n1, m: 1 + m1})), t, n1, m1)
    if any(c < 0 for c in P.coeffs()): rest.append((g, fs, ids))
print("vertex polynomials:", len(V), "; not settled by W >= a coefficientwise:", len(rest))
for g, fs, ids in rest: print("  ", fs, "   formulas", sorted(set(ids)))
pickle.dump(rest, open('hull_rest.pkl', 'wb'))
