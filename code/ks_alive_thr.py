"""Threshold from ALIVE words (K entered at tier i and carried to the end): left vector after the entering letter,
(ff, fe + ee*y, fd, fc + ec*y) with y at the ends of the reachable range at tier i-1 (all words), against the backward cone
of right vectors through carrying letters (mid 7-16) from the last letters.  Compared with the rule.
Usage: ks_alive_thr.py T count seed"""
import sys, random, pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
from ks_tletters import STATES, W, n
from ks_rule import forms
from ks_dead_thr import CF, CM, CL
ST = "fedc"
def extreme(V):
    V = np.array(V); s = np.abs(V).sum(1); V = V[s > 1e-300] / s[s > 1e-300, None]
    V = np.unique(np.round(V, 12), axis=0); keep = []
    for i in range(len(V)):
        o = [j for j in range(len(V)) if j != i]
        if not o: keep.append(i); continue
        r = linprog(np.zeros(len(o)), A_eq=V[o].T, b_eq=V[i], bounds=[(0, None)] * len(o), method="highs")
        if r.status != 0: keep.append(i)
    return V[keep]
def alive_ok(ns, Wv):
    T = len(ns); L = T - 1; g = lambda d, k, t: d[k](ns[t], Wv) if k in d else 0.0
    Yall = [None] * T
    ys = [g(d, 'fe', 0) / g(d, 'ff', 0) for d in CF if g(d, 'ff', 0) != 0]; Yall[0] = (min(ys), max(ys))
    for t in range(1, L):
        ys = []
        for d in CM:
            ff = g(d, 'ff', t)
            if ff: ys += [(g(d, 'fe', t) + g(d, 'ee', t) * y) / ff for y in Yall[t - 1]]
        Yall[t] = (min(ys), max(ys))
    R = extreme([[g(d, p + 'b', L) for p in ST] for d in CL if any(g(d, p + 'b', L) for p in ST)])
    for i in range(L - 1, -1, -1):
        # entry at tier i, tail cone R (tiers i+1..L)
        if i == 0: lefts = [np.array([g(d, 'f' + q, 0) for q in ST]) for d in CF[3:8]]   # entering first letters only (1, 2 start dead)
        else:
            lefts = []
            for d in CM[17:]:
                for y in Yall[i - 1]:
                    lefts.append(np.array([g(d, 'ff', i), g(d, 'fe', i) + g(d, 'ee', i) * y, g(d, 'fd', i), g(d, 'fc', i) + g(d, 'ec', i) * y]))
        if len(R) == 0: return False   # non-pointed tail cone (only below the letters' region)
        for lv in lefts:
            if (R @ lv).min() < -1e-9 * np.abs(lv).max(): return False
        if i >= 1:
            R = extreme([np.array([[g(d, p + q, i) for q in ST] for p in ST]) @ r for r in R for d in CM[7:17]])
    return True
def thr(ns):
    lo, hi = 0.0, 1.0
    while not alive_ok(ns, hi): lo, hi = hi, 2 * hi
    for _ in range(45):
        m = (lo + hi) / 2
        if alive_ok(ns, m): hi = m
        else: lo = m
    return hi
if __name__ == "__main__":
    T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); random.seed(SEED)
    for ns in [[1] * T] + [[random.randint(1, 4) for _ in range(T)] for _ in range(CNT)]:
        f = forms(ns); a = thr(ns)
        print(ns, f"alive {a:.4f}  K_L {f[-1]:.4f}  max {max(f):.4f}", "ALIVE=K_L" if abs(a - f[-1]) < 1e-6 * a else ("ALIVE<=max" if a <= max(f) * (1 + 1e-9) else "ALIVE>max!"), flush=True)
