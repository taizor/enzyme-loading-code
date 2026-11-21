"""Class (ii): closed words with no rise = single-variable prefix on tiers 0..L-1 (level 1) and a last generator into level 1
(GENF, 42).  Decoupled test as for Theorem 103: U part t_f + y.t_U >= 0 on H_{L-1} (exact support recursion over the
24 single-variable level-1 maps from the closed H_0), K part c t_c + D.t_D >= 0 on the box |c| = 1, D1 >= W - 2Pi + 2,
|D2| <= theta D1 (and on the pure vectors c = 0, D = (lambda, 0)), P part mirror.  Prints the smallest relative margins.
Usage: ksp_norise_dec.py n0,..,nL [...]  (env F = W/W*)"""
import sys, os, math, numpy as np
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A, B = M.A, M.B
sys.argv = _A

def maps(nv, Wv):
    out = []
    for e in M.MID11:
        m = A.mat(e, nv, Wv)
        if abs(m[0, 0]) < 1e-12: continue
        out.append((m[1, 1] / m[0, 0], m[0, 1] / m[0, 0], m[0, 2] / m[0, 0]))   # y -> g y + (a, b)
    return out

def hsup(ns, Wv, u):
    n0 = ns[0]; pts = []
    for e in M.START["closed"][0]:
        r = A.mat(e, n0, Wv, 1, 9)[0]
        if abs(r[0]) > 0: pts.append(r[1:3] / r[0])
    P = np.array(pts); u = np.asarray(u, float); a, b = (P @ u).max(), (P @ -u).max()
    for nv in ns[1:]:
        na = nb = -np.inf
        for g, aa, bb in maps(nv, Wv):
            vu = aa * u[0] + bb * u[1]
            na = max(na, (g * a if g >= 0 else -g * b) + vu); nb = max(nb, (g * b if g >= 0 else -g * a) - vu)
        a, b = na, nb
    return a

for s in _A[1:]:
    ns = [int(x) for x in s.split(",")]; L = len(ns) - 1; Wv = M.wclosed(ns) * float(os.environ.get("F", "1"))
    pre = ns[:L]                                   # prefix tiers 0..L-1
    Y = max(hsup(pre, Wv, u) for u in ((1, 0), (-1, 0), (0, 1), (0, -1)))
    Pi = np.prod([x + 1 for x in pre])
    th = (1 + Y / (Wv - Y)) * math.exp(6 * sum(pre[1:]) / Wv ** 2) - 1
    worstU = np.inf; worstK = np.inf
    for ents in A.GENF:
        t = np.zeros(9)
        for j, f in ents: t[j] = f(ns[L], Wv)
        if t[0] != 0 or np.any(t[1:3]):
            mU = t[0] - hsup(pre, Wv, -t[1:3]) if np.any(t[1:3]) else t[0]
            worstU = min(worstU, mU / max(abs(t[0]), 1e-300) if t[0] else (np.inf if mU >= 0 else -np.inf))
        for (cc, d1, d2) in ((t[3], t[4], t[5]), (t[6], t[8], t[7])):
            if cc == 0 and d1 == 0 and d2 == 0: continue
            D1 = Wv - Y
            mK = min(D1 * (d1 - abs(d2) * th) - abs(cc), d1)        # box with D1 minimal, and pure vector
            worstK = min(worstK, mK / max(abs(d1), 1e-300))
    print(f"n = {ns}, W = {Wv:.2f}: min rel. U margin {worstU:+.4f}, K/P box margin {worstK:+.4f}, theta {th:.3f}", flush=True)
