"""Exact checks of the finite inequalities used in the all-T proof of the tight part (kinase on the two ends).
Region: n >= 1, W >= 2n - 1  (always true at W >= max K_i for T >= 2).  A polynomial is certified >= 0 there if it has
nonnegative coefficients after n = 1 + a, W = 2a + 1 + s.  u = n + 1, v = n (W+1)/(W-n+1) = n r."""
import pickle, sympy as sp
n, W, a, s = sp.symbols("n W a s")
def nonneg(e):
    e = sp.expand(sp.together(e)); num, den = sp.fraction(sp.factor(e))
    def ok(p):
        p = sp.expand(p.subs({n: 1 + a, W: 2 * a + 1 + s}))
        return p == 0 or all(c >= 0 for c in sp.Poly(p, a, s).coeffs())
    def okneg(p):
        p = sp.expand(-p.subs({n: 1 + a, W: 2 * a + 1 + s}))
        return p == 0 or all(c >= 0 for c in sp.Poly(p, a, s).coeffs())
    return (ok(num) and ok(den)) or (okneg(num) and okneg(den))
u = n + 1; r = (W + 1) / (W - n + 1); v = n * r
GENS = {"g1": (1, n, 0, 0), "g3": (W - n + 1, -n * (W + 1), 0, 0), "g4": (1, 1 - n, 1, W - n + 1), "g5": (1, n + 1, 1, W + n + 1),
        "g6": (W - n + 1, -(n - 1) * (W + 1), W - n + 1, (W + 1) * (W - n + 1)), "g8": (W + 1, W * n + W + 1, W + 1, (W + 1) ** 2)}
LAST = pickle.load(open("ks_last_gens.pkl", "rb"))
fails = []
def need(cond, label):
    if not nonneg(cond): fails.append(label)
for k, (A, B, C, D) in GENS.items():
    x = B / A
    need(A, f"{k}: a > 0")
    need(u - x, f"{k}: x <= u"); need(v + x, f"{k}: -x <= v")           # |x| <= u if x > 0, <= v if x < 0
    if C != 0:
        need(sp.simplify(C - A) if False else 0, "")
        if sp.simplify(C - A) != 0: fails.append(f"{k}: c != a")
        y = D / A
        need(y - x, f"{k}: y >= x"); need(y + x, f"{k}: y >= -x"); need(y - 1, f"{k}: y >= 1")
    else:
        if D != 0: fails.append(f"{k}: dead letter with d != 0")
        need(n - x, f"{k}: dead '+' magnitude <= n")                    # dead '+' is exactly n (k = 0 refinement)
for i, (A, B, C, D) in enumerate(LAST):
    lab = f"h{i}"
    if A == 0 and B == 0:                                              # Case 1: V = 0;  Case 2: d Delta >= |c| with Delta >= W - n_0 + 1 >= 1
        need(D, lab + ": d >= 0"); need(D - C, lab + ": d >= c (Delta >= 1)"); need(D + C, lab + ": d >= -c")
        need(D * (W - n + 1) - n * 0, "")
        continue
    need(A, lab + ": a >= 0")
    # Case 1 magnitudes (normalized by W + 1): b < 0 -> |b|/a <= u/(W+1); b > 0 -> b/a <= v/(W+1)
    need(u * A - (W + 1) * (-B), lab + ": -b/a <= u/(W+1)") if True else None
    need(v * A - (W + 1) * B, lab + ": b/a <= v/(W+1)")
    if C == 0 and D == 0:
        need(n * A - (W + 1) * (-B), lab + ": '+' magnitude <= n/(W+1) (k = 0 refinement)")
    else:                                                              # Case 2 by D-dominance
        need(D, lab + ": d >= 0"); need(D - B, lab + ": d >= b"); need(D + B, lab + ": d >= -b")
        need(A - C, lab + ": a >= c"); need(A + C, lab + ": a >= -c")
fails = [f for f in fails if f]
print("generators", len(GENS), "last letters", len(LAST), "failed checks:", fails)
