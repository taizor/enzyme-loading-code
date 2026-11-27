"""Alive words, backward normalized tail state: r = (r_f, r_e, r_d, r_c), r_c = cb * prod cc > 0 for last letters with
cb > 0; p = r_f/r_c, q = r_e/r_c, s = r_d/r_c.  Carriers: s -> (dd s + dc)/cc (one-dimensional!),
(p, q) -> ((ff p + fe q)/cc, ee q/cc).  Last letters with cb = 0 (3, 4) give pure f/e rays (r_c = r_d = 0).
RELAXATION: entry condition  ff p + (fe + ee y) q + fd s + fc + ec y >= 0  checked with (p, q) over its reachable set
and s over its reachable interval INDEPENDENTLY (plus the pure f/e rays).  Compare the relaxed threshold with the rule.
Usage: ks_alive_decouple.py n0,n1,... [...]"""
import sys, numpy as np
from scipy.spatial import ConvexHull
from ks_dead_thr import CF, CM, CL
from ks_rule import forms
BOX = False
def hull2(P):
    if BOX:
        P = np.array(P); a0, b0 = P.min(0); a1, b1 = P.max(0); return np.array([[a0, b0], [a0, b1], [a1, b0], [a1, b1]])
    P = np.unique(np.round(np.array(P), 13), axis=0)
    if len(P) <= 3: return P
    try: return P[ConvexHull(P).vertices]
    except Exception: return P
def check(ns, Wv):
    T = len(ns); L = T - 1; g = lambda d, k, t: d[k](ns[t], Wv) if k in d else 0.0
    Y = [None] * T; ys = [g(d, 'fe', 0) / g(d, 'ff', 0) for d in CF if g(d, 'ff', 0)]; Y[0] = (min(ys), max(ys))
    for t in range(1, L):
        ys = [(g(d, 'fe', t) + g(d, 'ee', t) * y) / g(d, 'ff', t) for d in CM if g(d, 'ff', t) for y in Y[t - 1]]; Y[t] = (min(ys), max(ys))
    PQ = hull2([(g(d, 'fb', L) / g(d, 'cb', L), g(d, 'eb', L) / g(d, 'cb', L)) for d in CL if g(d, 'cb', L) > 0])
    S = [g(d, 'db', L) / g(d, 'cb', L) for d in CL if g(d, 'cb', L) > 0]; S = (min(S), max(S))
    FE = [np.array([g(d, 'fb', L), g(d, 'eb', L)]) for d in CL if g(d, 'cb', L) == 0 and (g(d, 'fb', L) or g(d, 'eb', L))]
    for i in range(L - 1, -1, -1):
        if i == 0: lefts = [[g(d, 'f' + q, 0) for q in "fedc"] for d in CF[3:8]]
        else: lefts = [[g(d, 'ff', i), g(d, 'fe', i) + g(d, 'ee', i) * y, g(d, 'fd', i), g(d, 'fc', i) + g(d, 'ec', i) * y] for d in CM[17:] for y in Y[i - 1]]
        for a, b, c, e in lefts:
            v = min(a * p + b * q for p, q in PQ) + min(c * s for s in S) + e
            if v < -1e-9 * (abs(a) + abs(b) + abs(c) + abs(e)) * max(1, max(abs(PQ).max(), 1)): return False
            for r in FE:
                if a * r[0] + b * r[1] < -1e-9 * (abs(a) + abs(b)) * np.abs(r).max(): return False
        if i >= 1:
            newPQ, newS, newFE = [], [], []
            for d in CM[7:17]:
                ff, fe, ee, dd, dc, cc = (g(d, k, i) for k in ("ff", "fe", "ee", "dd", "dc", "cc"))
                newPQ += [((ff * p + fe * q) / cc, ee * q / cc) for p, q in PQ]
                newS += [(dd * s + dc) / cc for s in S]
                newFE += [np.array([ff * r[0] + fe * r[1], ee * r[1]]) for r in FE]
            PQ = hull2(newPQ); S = (min(newS), max(newS))
            FE = [r / np.abs(r).max() for r in newFE]
            ang = sorted(FE, key=lambda r: np.arctan2(r[1], r[0])); FE = [ang[0], ang[-1]] if ang else []
    return True
def thr(ns):
    lo, hi = 0.0, 1.0
    while not check(ns, hi): lo, hi = hi, 2 * hi
    for _ in range(45):
        m = (lo + hi) / 2
        if check(ns, m): hi = m
        else: lo = m
    return hi
if __name__ == "__main__":
    import ks_alive_thr as A
    for arg in sys.argv[1:]:
        ns = [int(x) for x in arg.split(",")]; f = forms(ns)
        print(ns, f"relaxed {thr(ns):.4f}  true alive {A.thr(ns):.4f}  K_L {f[-1]:.4f}  max {max(f):.4f}", flush=True)
