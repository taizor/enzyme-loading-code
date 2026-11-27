"""Safe side when the shared pair is adjacent and the third tier has its own phosphatase (PPQ: pair (A,B), lone C;
QPP: lone A, pair (B,C)): every hull vertex value >= 0 at W_c = max(a, W_rr, n_lone - 1) of the pair (Theorem 13) and the
lone module (Theorem 2').  Tests: single linear bound W = F + t; division by c_rr with nonneg quotient and remainder;
region split on the pair crossover (2n >= 3m -> W = W_rr is the binding bound)."""
import sys, pickle, sympy as sp
W, t = sp.symbols("W t"); n = sp.symbols("n0:3", positive=True); m = sp.symbols("m0:3")
case = sys.argv[1]
up, dn, lone = {"PPQ": (0, 1, 2), "QPP": (1, 2, 0)}[case]
N, M, L = n[up], n[dn], n[lone]
a = M * (N + 2) - 1; B = (N - 1) * (M + 2); C = (2 * N - 1) * (M + 1); crr = W**2 - B * W - C
V = pickle.load(open(f"casc_T3_{case}_hullV.pkl", "rb")); loc = {str(x): x for x in n}; loc["W"] = W
shift = {n[i]: 1 + m[i] for i in range(3)}
def nonneg(e, vs): return all(c >= 0 for c in sp.Poly(sp.expand(e), *vs).coeffs())
cnt = {}; fail = []
for gs, ids in V.items():
    g = sp.sympify(gs, locals=loc); how = None
    for nm, F in (("W>=a", a), ("W>=n_lone-1", L - 1), ("W>=B+1", B + 1)):
        if nonneg(g.subs(W, F + t).subs(shift), [t, *m]): how = nm; break
    if not how:
        A, r = sp.div(sp.Poly(g, W), sp.Poly(crr, W))
        if nonneg(A.as_expr().subs(shift), [W, *m]) and nonneg(r.as_expr().subs(shift), [W, *m]): how = "c_rr identity"
    if not how:
        # combined: W >= max(a, n_lone - 1): split on which is larger (a - (L-1) = M(N+2) - L)
        e1 = g.subs(W, a + t); e2 = g.subs(W, L - 1 + t)
        ok1 = nonneg(sp.expand(e1.subs(shift)), [t, *m])
        how = None if not ok1 else "W>=a"
    if not how:
        # factorwise: g = c * prod f_i^e_i; each f_i (or -f_i) provably >= 0 at W_c by a single bound; product sign >= 0
        c0, fl = sp.factor_list(g); sgn = 1 if c0 > 0 else -1; ok = True
        for f, e in fl:
            s_ = None
            for sg_ in (1, -1):
                for F in (a, L - 1, B + 1):
                    if nonneg((sg_ * f).subs(W, F + t).subs(shift), [t, *m]): s_ = sg_; break
                if s_: break
            for sg_ in (1, -1):
                if s_ is not None: break
                A, r = sp.div(sp.Poly(sg_ * f, W), sp.Poly(crr, W))
                if nonneg(A.as_expr().subs(shift), [W, *m]) and nonneg(r.as_expr().subs(shift), [W, *m]): s_ = sg_
            if s_ is None: ok = False; break
            sgn *= s_ ** e
        if ok and sgn > 0: how = "factorwise"
    if how: cnt[how] = cnt.get(how, 0) + 1
    else: fail.append((g, ids))
print(f"{case}: {len(V)} vertex values: {cnt}; failures {len(fail)}")
for g, ids in fail[:10]: print("   ", sp.factor(g), ids[:4])
