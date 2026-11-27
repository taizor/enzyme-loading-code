"""Complete safe-side check for skip-level sharing (P on A and C, Q on B), all sizes:
every hull vertex value is >= 0 at W_c = max(G1, G2, G3, R1, R2).
 (a) 2,407 values: nonnegative coefficients after W = G_k + t (single k), n_i = 1 + m_i;
 (b) Q1, Q2 themselves, and (W + c) Q_j + n0 n1 n2 (W + 1) * (positive) for four more (division identities);
 (c) formula 1192: region split n0 >= n1 (W = G1 + t) / n1 >= n0 (W = G2 + t), sub-cases, and sizes (1,1,1) exactly."""
import pickle, sympy as sp
W, t, d, d1, k1 = sp.symbols("W t d d1 k1"); n = sp.symbols("n0:3", positive=True); n0, n1, n2 = n; m = sp.symbols("m0:3")
G = {"G1": (n2 + 1) * (n0 * (n1 + 1) - 1), "G2": (n2 + 1) * (n1 * (n0 + 1) - 1), "G3": n2 * ((n0 + 1) * (n1 + 1) - 1) - 1}
Bq = {"Q1": n0*n1*n2 + n1*n2 + n1 + n2 - 2, "Q2": n0*n1*n2 + n0*n2 + n0 + n2 - 2}
Cq = {"Q1": n0*n1*n2 + n1 + n2 - 1, "Q2": n0*n1*n2 + n0 + n2 - 1}
Q = {j: W**2 - Bq[j] * W - Cq[j] for j in Bq}
V = pickle.load(open("casc_T3_PQP_hullV.pkl", "rb")); loc = {str(x): x for x in n}; loc["W"] = W
shift = {n[i]: 1 + m[i] for i in range(3)}
def nonneg(expr, vars_): return all(c >= 0 for c in sp.Poly(sp.expand(expr), *vars_).coeffs())
cnt = {"single": 0, "Q-identity": 0, "1192": 0}; fail = []
for gs, ids in V.items():
    g = sp.sympify(gs, locals=loc)
    if any(nonneg(g.subs(W, F + t).subs(shift), [t, *m]) for F in G.values()): cnt["single"] += 1; continue
    ok = False
    for j in Q:
        A, r = sp.div(sp.Poly(g, W), sp.Poly(Q[j], W))
        # A(W) >= 0 and r(W) >= 0 for W >= 0, n >= 1: check coefficientwise in W and m
        if nonneg(A.as_expr().subs(shift), [W, *m]) and nonneg(r.as_expr().subs(shift), [W, *m]): ok = True; break
    if ok: cnt["Q-identity"] += 1; continue
    # formula 1192 route
    good = True
    for sub, F in (({n0: n1 + d}, G["G1"]), ({n1: n0 + d}, G["G2"])):
        base = sp.expand(g.subs(W, F + t).subs(sub, simultaneous=True)); other = n1 if n0 in sub else n0
        good &= nonneg(base.subs({other: 2 + m[1], n2: 1 + m[2]}), [t, d, m[1], m[2]])
        e0 = base.subs({other: 1})
        good &= nonneg(e0.subs({d: 1 + d1, n2: 1 + m[2]}), [t, d1, m[2]])
        good &= nonneg(e0.subs({d: 0, n2: 2 + k1}), [t, k1])
    r111 = 1 + sp.sqrt(3)   # W_c at sizes (1,1,1) = largest root of Q1 = Q2
    good &= sp.simplify(g.subs({n0: 1, n1: 1, n2: 1, W: r111})) > 0
    if good: cnt["1192"] += 1
    else: fail.append(g)
print(f"{len(V)} vertex values: {cnt}; failures: {len(fail)}")
print("SAFE SIDE (skip-level sharing) PROVED:", not fail)
