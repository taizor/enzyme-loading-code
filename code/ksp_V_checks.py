"""The canonical tail V of the main last form for even T (Theorem 68's suffix: tier L-2 C0 (a,0) + C1 (0,0) with
kappa (0,0), tier L-1 the single C0 at (b,0) with kappa (0,b), tier L FC (c,0) + X (0,0)), as a level-1 right vector at
cut L-3 (ksp_tail_V.pkl):
   s_f = W^2 - W(abc + ac + c - 2) - 2abc - ac - c + 1,   s_U = (a+1)(x~, -z~),  x~ = W - c + 1,  z~ = c((b+1)W + 2b + 1),
   K row: s_c = W - 2abc - ac - c + 1,  (k_1, k_2) = (W + a + 1)(W - c + 1, -c(2b+1)),   P row = 0.
 sym Tmax   identity  s_f - (a+1) beta_{L-3}(z~, x~) == Q_L(W)  (main last form, ksp_rule.last_even) for even T <= Tmax,
            symbolic in all n_j and W.  (beta_t(x, z) of Lemma 82; by the exchange symmetry h(-s_U) = (a+1) h(z~, -x~),
            and for even T the cut L-3 is even, where the claim of Lemma 82 gives h_{L-3}(u_0) = beta_{L-3}.)
 num N      numerical: s_f - h_{L-3}(-s_U) (exact h by Lemma 77) equals Q_L for even T and exceeds it for odd T.
Usage: ksp_V_checks.py sym 10 | num 300"""
import sys, pickle, random, numpy as np, sympy as sp
_a = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_l1class as A
from ksp_rule import last_even, all_forms
W, a, b, c = sp.symbols("W a b c")
V = pickle.load(open("ksp_tail_V.pkl", "rb"))
def beta(ns, t, x, z):
    v = (ns[0] + 1) * x + ns[0] * z
    for j in range(1, t + 1): v = (ns[j] + 1) * v + ns[j] * (x if j % 2 else z)
    return v
if __name__ == "__main__":
    if _a[1] == "sym":
        for T in range(4, int(_a[2]) + 1, 2):
            L = T - 1; n = list(sp.symbols(f"n0:{T}")); sub = {a: n[L - 2], b: n[L - 1], c: n[L]}
            r = [sp.expand(e.subs(sub)) for e in V]; xt = W - n[L] + 1; zt = n[L] * ((n[L - 1] + 1) * W + 2 * n[L - 1] + 1)
            lhs = sp.expand(r[0] - (n[L - 2] + 1) * beta(n, L - 3, zt, xt))
            B_, D_ = last_even(n)[0]; Q = sp.expand((W + 1) ** 2 - B_ * (W + 2) + D_)
            print(f"T = {T}: s_f - (a+1) beta_(L-3)(z~, x~) == Q_L: {sp.expand(lhs - Q) == 0}", flush=True)
    else:
        f = sp.lambdify((a, b, c, W), V, "math"); random.seed(2); bad = 0; cnt = 0; mo = np.inf
        for _ in range(int(_a[2])):
            T = random.randint(4, 11); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
            F = all_forms([sp.Integer(v) for v in ns]); Wv = random.uniform(5, 3000)
            v = f(ns[L - 2], ns[L - 1], ns[L], Wv); hm, _ = A.h_pair(L - 3, ns, -np.array([[v[1], v[2]]])); val = v[0] - hm[0]
            QL = (Wv + 1) ** 2 - float(F[L][0]) * (Wv + 2) + float(F[L][1]); cnt += 1
            if T % 2 == 0 and abs(val - QL) > 1e-9 * max(abs(val), abs(QL), 1): bad += 1
            if T % 2 == 1: mo = min(mo, val - QL)
            if T % 2 == 1 and val < QL - 1e-9 * abs(QL): bad += 1
        print(f"{cnt} random (size, W): violations {bad}; odd T: min (value - Q_L) = {mo:.3e}")
