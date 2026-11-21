"""Carrier words in the X part of Proposition 81 as a one-dimensional Bellman recursion (exploration).
State after carrying back to cut t: (s_f, sigma) with s_U = -sigma u0, u0 = (x, -z), x = A_L, z = W + 1.
A carrier (g, v) at tier t gives sigma' = g sigma, s_f' = s_f - sigma v.u0.  Worst case over all continuations:
 s_f - |sigma| Gamma_t^{sgn sigma} >= 0 with
 Gamma_t^+ = max(n B_t, (n-1) Gamma_{t-1}^+ + n x, Gamma_{t-1}^- + n (x+z), (n+1) Gamma_{t-1}^- + n z)
 Gamma_t^- = max(n B_t, (n-1) Gamma_{t-1}^- + n z, Gamma_{t-1}^+ + n (x+z), (n+1) Gamma_{t-1}^+ + n x)
 B_t = beta_{t-1} + c_t (Lemma 82);  Gamma_0^+- = n_0 (x + z)  (X on tier 0; entering first letters are not included).
Relevant sign at cut t: eps_t = (-1)^(L-t).  Records which option attains the relevant / other value and R_t - O_t.
Usage: ksp_gamma.py ntests"""
import sys, random, collections, sympy as sp
from ksp_rule import all_forms
NT = int(sys.argv[1]); random.seed(2); att = collections.Counter(); mn = 1e99; thr_bad = 0; tot = 0
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(v) for v in ns]):
        bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
def gammas(ns, W, rec=None):
    L = len(ns) - 1; c = ns[L]; x = (c + 1) * (W + 2) - 1; z = W + 1; n0 = ns[0]
    beta = (n0 + 1) * x + n0 * z; Gp = Gm = n0 * (x + z)
    for t in range(1, L - 1):
        n = ns[t]; ct = x if t % 2 else z; B = beta + ct
        op = {"stop": n * B, "keep": (n - 1) * Gp + n * x, "flip1": Gm + n * (x + z), "flip": (n + 1) * Gm + n * z}
        om = {"stop": n * B, "keep": (n - 1) * Gm + n * z, "flip1": Gp + n * (x + z), "flip": (n + 1) * Gp + n * x}
        Gp, Gm = max(op.values()), max(om.values()); beta = (n + 1) * beta + n * ct
        if rec is not None:
            eps = (-1) ** (L - t); rel, oth = (op, om) if eps > 0 else (om, op)
            rec.append((max(rel, key=rel.get), max(oth, key=oth.get), (max(rel.values()) - max(oth.values())) / (x - z)))
    return Gp, Gm, x, z
for _ in range(NT):
    T = random.randint(4, 11); ns = [random.choice([1, 1, 2, 3, 6, 20]) for _ in range(T)]; L = T - 1; r = roots(ns); Ws = max(r[:L - 1])
    for f in (1.0, 2.0, 50.0):
        rec = []; gammas(ns, f * Ws, rec)
        for a, b_, d in rec: att[("relevant", a)] += 1; att[("other", b_)] += 1; mn = min(mn, d)
    # threshold of  s_f^(L-2) >= (b+1) Gamma^+_{L-2}
    def ok(W):
        Gp, Gm, x, z = gammas(ns, W); return (W + 1) ** 2 - ns[L - 1] * x - (ns[L - 1] + 1) * Gp >= 0
    lo, hi = 0.0, 4 * Ws
    for _ in range(80):
        m = (lo + hi) / 2
        if ok(m): hi = m
        else: lo = m
    tot += 1; thr_bad += abs(hi - Ws) > 1e-7 * Ws
print("attained by:", dict(att)); print(f"min (R_t - O_t)/(x - z) = {mn:.4f}"); print(f"threshold of the Bellman condition = max_(i<=L-2) W_i: {tot - thr_bad}/{tot}")
