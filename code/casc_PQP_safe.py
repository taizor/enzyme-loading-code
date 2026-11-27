"""Safe side, skip-level sharing (P on tiers A and C, Q on B): W_c = max(G1, G2, G3, R1, R2), R_j = largest root of Q_j.
Stage 1: g(G_k + t) coefficientwise >= 0 (n_i = 1 + m_i) for some linear bound k.
Stage 2 (rest): for a quadratic bound Q_j with W = R_j + s, R_j = B_j + 1 + rho (rho >= 0 to be checked), use g mod Q_j."""
import sys, pickle, sympy as sp
W, t, s, rho = sp.symbols("W t s rho"); n = sp.symbols("n0:3", positive=True); mm = sp.symbols("m0:3")
n0, n1, n2 = n
G = {"G1": (n2 + 1) * (n0 * (n1 + 1) - 1), "G2": (n2 + 1) * (n1 * (n0 + 1) - 1), "G3": n2 * ((n0 + 1) * (n1 + 1) - 1) - 1}
Bq = {"Q1": n0 * n1 * n2 + n1 * n2 + n1 + n2 - 2, "Q2": n0 * n1 * n2 + n0 * n2 + n0 + n2 - 2}
Cq = {"Q1": n0 * n1 * n2 + n1 + n2 - 1, "Q2": n0 * n1 * n2 + n0 + n2 - 1}
V = pickle.load(open("casc_T3_PQP_hullV.pkl", "rb")); loc = {str(x): x for x in n}; loc["W"] = W
shift = {n[i]: 1 + mm[i] for i in range(3)}
rest = []; by = {}
for gs, ids in V.items():
    g = sp.sympify(gs, locals=loc); done = None
    for k, F in G.items():
        P = sp.Poly(sp.expand(g.subs(W, F + t).subs(shift)), t, *mm)
        if all(c >= 0 for c in P.coeffs()): done = k; break
    if done: by[done] = by.get(done, 0) + 1
    else: rest.append((g, ids))
print(f"{len(V)} vertex values; settled by a single linear bound: {by}; remaining {len(rest)}")
for g, ids in rest[:40]: print("  ", sp.factor(g), "  formulas", ids[:4])
pickle.dump(rest, open("casc_T3_PQP_rest.pkl", "wb"))
