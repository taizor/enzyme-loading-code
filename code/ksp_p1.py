"""Problem P1: the canonical F1 tail r (ksp_tailII.py) against all single-variable prefixes, by the exact reduction
  (i)  carriers on tiers t+1..L-2, a non-carrier letter E at tier t >= 1:  (a0, a) = E_U-rows applied to the carried r,
       condition a0 - h_{t-1}(-a) >= 0   (Lemma 77 gives h);
  (ii) carriers on tiers 1..L-2 and any first letter: v_0 . r_carried >= 0.
Carrier sets: 'all' (every C0 vertex letter), 'AB' (A or B on each tier), 'alt' (A if L-1-t even else B: Theorem 68).
Threshold by bisection, compared with max_{i <= L-2} W_i.  Usage: ksp_p1.py T nsizes [nmax] [seed] [modes]"""
import sys, pickle, random, itertools, numpy as np, sympy as sp
_a = sys.argv[:]; T = int(_a[1]); NSZ = int(_a[2]); NMAX = int(_a[3]) if len(_a) > 3 else 3; SEED = int(_a[4]) if len(_a) > 4 else 1
MODES = _a[5].split(",") if len(_a) > 5 else ["all", "AB", "alt"]
sys.argv = ["x", "4", "1"]
import ksp_l1class as A
from ksp_rule import all_forms
L = T - 1; W, n, b, c = sp.symbols("W n b c"); LET = A.LET
RT = [sp.lambdify((b, c, W), x, "math") for x in pickle.load(open("ksp_tailII.pkl", "rb"))]
def c0(ch): return [A.lam(Lt, A.L1, A.L1) for Lt, (vb, cc) in LET["mid"] if len(vb) == 1 and vb[0][0] == "C0" and cc == ch][0]
CA, CB = c0(((1, 0), (0, 1))), c0(((1, 0), (0, 0)))
def carriers(mode, t):
    if mode == "all": return A.MID["C0"]
    if mode == "AB": return [CA, CB]
    return [CA if (L - 1 - t) % 2 == 0 else CB]
def worst(ns, Wv, mode):
    r = np.array([[f(ns[L - 1], ns[L], Wv) for f in RT]]); w = np.inf; R = {L - 2: r}
    for t in range(L - 2, 0, -1):
        R[t - 1] = np.vstack([(A.mat(e, ns[t], Wv) @ R[t].T).T for e in carriers(mode, t)])
    for s in range(1, L - 1):
        for kind in ("C1", "FC", "X"):
            for e in A.MID[kind]:
                Am = R[s] @ A.mat(e, ns[s], Wv)[:3].T; hm, hp = A.h_pair(s - 1, ns, -Am[:, 1:3])
                sc = np.abs(Am[:, 0]) + np.maximum(np.abs(hm), np.abs(hp)); sc[sc == 0] = 1; w = min(w, ((Am[:, 0] - hm) / sc).min())
    for kind in ("C0", "FC", "X"):
        for e in A.FIRST[kind]:
            v = A.mat(e, ns[0], Wv, 1, 9)[0]; P = R[0] @ v; Q = np.abs(R[0]) @ np.abs(v); Q[Q == 0] = 1; w = min(w, (P / Q).min())
    return w
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(x) for x in ns]):
        bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
if __name__ == "__main__":
    random.seed(SEED)
    for _ in range(NSZ):
        ns = [random.randint(1, NMAX) for _ in range(T)]; r = roots(ns); exp = max(r[:L - 1]); res = []
        for mode in MODES:
            lo, hi = 0.5, 2 * max(r)
            for _ in range(50):
                m = (lo + hi) / 2
                if worst(ns, m, mode) >= -1e-10: hi = m
                else: lo = m
            res.append(f"{mode} {hi:.5f}{'' if abs(hi - exp) < 1e-7 * exp else ' DIFF'}")
        print(f"T = {T}, n = {ns}: " + "; ".join(res) + f" | max_(i<=L-2) W_i = {exp:.5f} (i = {r.index(exp)})", flush=True)
