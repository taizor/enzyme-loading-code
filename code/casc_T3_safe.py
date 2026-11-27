"""Safe side for the 3-tier single-phosphatase cascade: every hull vertex value g(n0,n1,n2,W) >= 0 at W_c = max(F1..F4).
Test 1: for some k, g(F_k + t) with n_i = 1 + m_i has nonnegative coefficients (then g >= 0 for W >= F_k, hence at W_c).
Remaining ones are printed for a separate argument."""
import sys, pickle, sympy as sp
W, t = sp.symbols("W t"); n = sp.symbols("n0:3", positive=True); mm = sp.symbols("m0:3")
n0, n1, n2 = n
FS = {"F1": (n2 + 1) * ((n0 + 1) * (n1 + 1) - 2), "F2": (n2 + 1) * (n1 * (n0 + 2) - 1),
      "F3": n2 * ((n0 + 2) * (n1 + 1) - 2) - 1, "F4": n2 * ((n0 + 2) * n1 + 2) - 1}
V = pickle.load(open(sys.argv[1], "rb")); loc = {str(s): s for s in n}; loc["W"] = W
shift = {n[i]: 1 + mm[i] for i in range(3)}
rest = []; by = {}
for gs, ids in V.items():
    g = sp.sympify(gs, locals=loc); done = None
    for k, F in FS.items():
        P = sp.Poly(sp.expand(g.subs(W, F + t).subs(shift)), t, *mm)
        if all(c >= 0 for c in P.coeffs()): done = k; break
    if done: by[done] = by.get(done, 0) + 1
    else: rest.append((g, ids))
print(f"{len(V)} vertex values; settled by a single bound W >= F_k: {by}; remaining {len(rest)}")
for g, ids in rest: print("  ", sp.factor(g), "  formulas", ids[:5])
pickle.dump(rest, open(sys.argv[1].replace(".pkl", "_rest.pkl"), "wb"))
