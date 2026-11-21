"""ksp_p1.py for any canonical tail (ksp_tail_<name>.pkl from ksp_tails_sym.py): threshold of "all single-variable
prefixes >= 0 against the tail", by bisection, compared with the roots of the forms.
Carrier sets: 'all', 'AB', 'alt' (A if L-1-t even else B), 'alt2' (the other phase).
Usage: ksp_p1g.py TAIL T nsizes [nmax] [seed] [modes]"""
import sys, pickle, random, numpy as np, sympy as sp
_a = sys.argv[:]; TAIL = _a[1]; T = int(_a[2]); NSZ = int(_a[3]); NMAX = int(_a[4]) if len(_a) > 4 else 3; SEED = int(_a[5]) if len(_a) > 5 else 1
MODES = _a[6].split(",") if len(_a) > 6 else ["all", "AB", "alt", "alt2"]
sys.argv = ["x", "4", "1"]
import ksp_l1class as A
from ksp_rule import all_forms
L = T - 1; W, n, b, c = sp.symbols("W n b c"); LET = A.LET
RT = [sp.lambdify((b, c, W), x, "math") for x in pickle.load(open(f"ksp_tail_{TAIL}.pkl", "rb"))]
def c0(ch): return [A.lam(Lt, A.L1, A.L1) for Lt, (vb, cc) in LET["mid"] if len(vb) == 1 and vb[0][0] == "C0" and cc == ch][0]
CA, CB = c0(((1, 0), (0, 1))), c0(((1, 0), (0, 0)))
def carriers(mode, t):
    if mode == "all": return A.MID["C0"]
    if mode == "AB": return [CA, CB]
    ph = (L - 1 - t) % 2 == 0
    if mode == "alt2": ph = not ph
    return [CA if ph else CB]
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
        ns = [random.randint(1, NMAX) for _ in range(T)]; r = roots(ns); res = []
        for mode in MODES:
            lo, hi = 0.5, 3 * max(r)
            for _ in range(50):
                m = (lo + hi) / 2
                if worst(ns, m, mode) >= -1e-10: hi = m
                else: lo = m
            idx = [i for i, x in enumerate(r) if abs(hi - x) < 1e-7 * x]
            res.append(f"{mode} {hi:.5f} form {idx if idx else 'NONE'}")
        print(f"{TAIL} T = {T}, n = {ns}: " + "; ".join(res) + f" | W* = {max(r):.5f} (i = {r.index(max(r))}), nforms {len(r)}", flush=True)
