"""Safe side of kinase sharing for ALL sizes: every symbolic hull vertex value g(W, nA, nB) (ks_vertex_values.pkl) is
>= 0 for W >= max(aP, aK), aP = nB(nA+2) - 1, aK = nA(nB+2) - 1.
Test 1: g(K + t, 1 + mA, 1 + mB) has only nonnegative coefficients for K = aP or K = aK (then g >= 0 above that form).
Test 2 (region split, aP >= aK iff nB >= nA): nB = nA + j with W = aP + t, and nA = nB + j with W = aK + t,
nonnegative coefficients in (m, j, t) in both regions.  Usage: ks_safe.py"""
import pickle, sympy as sp
V = pickle.load(open("ks_vertex_values.pkl", "rb"))
W, nA, nB, mA, mB, t, j, m = sp.symbols("W nA nB mA mB t j m")
loc = {"W": W, "nA": nA, "nB": nB}
aP = nB * (nA + 2) - 1; aK = nA * (nB + 2) - 1
nonneg = lambda e, vs: e == 0 or all(c >= 0 for c in sp.Poly(sp.expand(e), *vs).coeffs())
cnt = {"aP": 0, "aK": 0, "split": 0, "W-free": 0, "OPEN": 0}; open_ = []
for s in V:
    g = sp.sympify(s, locals=loc)
    if not g.has(W):
        ok = nonneg(g.subs({nA: 1 + mA, nB: 1 + mB}), (mA, mB)); cnt["W-free" if ok else "OPEN"] += 1
        if not ok: open_.append(s)
        continue
    done = False
    for name, K in (("aP", aP), ("aK", aK)):
        if nonneg(g.subs(W, K + t).subs({nA: 1 + mA, nB: 1 + mB}), (mA, mB, t)): cnt[name] += 1; done = True; break
    if done: continue
    r1 = nonneg(g.subs(W, aP + t).subs(nB, nA + j).subs(nA, 1 + m), (m, j, t))
    r2 = nonneg(g.subs(W, aK + t).subs(nA, nB + j).subs(nB, 1 + m), (m, j, t))
    if r1 and r2: cnt["split"] += 1
    else: cnt["OPEN"] += 1; open_.append(s)
print(f"{len(V)} vertex values: {cnt}")
for s in open_[:10]: print("  open:", sp.factor(sp.sympify(s, locals=loc)))
