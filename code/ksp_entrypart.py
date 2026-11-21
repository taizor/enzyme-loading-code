"""Entering letters (C1, FC) at tier t after the alternating carriers, against the canonical F1 tail (Proposition 81(1)):
threshold E_t of 'a0 - h_{t-1}(-a) >= 0 for all C1 / FC letters at tier t', compared with W_t and with 2 n_t Pi_t.
Usage: ksp_entrypart.py T nsizes [nmax] [seed]"""
import sys, random, numpy as np
_a = sys.argv[:]; T = int(_a[1]); NSZ = int(_a[2]); NMAX = int(_a[3]) if len(_a) > 3 else 4; SEED = int(_a[4]) if len(_a) > 4 else 1
sys.argv = ["x", str(T), "0"]
import ksp_p1 as P
A = P.A; L = T - 1
def entry_min(ns, Wv, t):
    r = np.array([[f(ns[L - 1], ns[L], Wv) for f in P.RT]])
    for s in range(L - 2, t, -1): r = (A.mat(P.carriers("alt", s)[0], ns[s], Wv) @ r.T).T
    w = np.inf
    for kind in ("C1", "FC"):
        for e in A.MID[kind]:
            Am = r @ A.mat(e, ns[t], Wv)[:3].T; hm, hp = A.h_pair(t - 1, ns, -Am[:, 1:3])
            w = min(w, ((Am[:, 0] - hm) / (np.abs(Am[:, 0]) + np.abs(hm) + 1e-300)).min())
    return w
random.seed(SEED); mx1 = 0; mx2 = 0; cnt = 0
for _ in range(NSZ):
    ns = [random.choice([1, 1, 2, 3, NMAX, 3 * NMAX]) for _ in range(T)]; rts = P.roots(ns)
    for t in range(1, L - 1):
        lo, hi = 0.0, 2 * max(rts)
        if entry_min(ns, hi, t) < -1e-11: print("NOT SAFE at 2 W*", ns, t); continue
        for _ in range(60):
            m = (lo + hi) / 2
            if entry_min(ns, m, t) >= -1e-11: hi = m
            else: lo = m
        Pi = np.prod([x + 1 for x in ns[:t]]); cnt += 1
        mx1 = max(mx1, hi / rts[t]); mx2 = max(mx2, hi / (2 * ns[t] * Pi))
print(f"T = {T}: {cnt} (size, t) pairs: max E_t / W_t = {mx1:.4f}; max E_t / (2 n_t Pi_t) = {mx2:.4f}")
