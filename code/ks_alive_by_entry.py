"""Alive threshold split by the entry tier: entry at L-1 (no carrier tail) vs entry at i <= L-2 (at least one carrier).
Usage: ks_alive_by_entry.py n0,n1,... [...]"""
import sys, numpy as np
import ks_alive_thr as A
from ks_rule import forms
def ok_restricted(ns, Wv, tiers):
    T = len(ns); L = T - 1; g = lambda d, k, t: d[k](ns[t], Wv) if k in d else 0.0
    Yall = [None] * T
    ys = [g(d, 'fe', 0) / g(d, 'ff', 0) for d in A.CF if g(d, 'ff', 0) != 0]; Yall[0] = (min(ys), max(ys))
    for t in range(1, L):
        ys = []
        for d in A.CM:
            ff = g(d, 'ff', t)
            if ff: ys += [(g(d, 'fe', t) + g(d, 'ee', t) * y) / ff for y in Yall[t - 1]]
        Yall[t] = (min(ys), max(ys))
    R = A.extreme([[g(d, p + 'b', L) for p in A.ST] for d in A.CL if any(g(d, p + 'b', L) for p in A.ST)])
    for i in range(L - 1, -1, -1):
        if len(R) == 0: return False
        if i in tiers:
            if i == 0: lefts = [np.array([g(d, 'f' + q, 0) for q in A.ST]) for d in A.CF[3:8]]
            else:
                lefts = [np.array([g(d, 'ff', i), g(d, 'fe', i) + g(d, 'ee', i) * y, g(d, 'fd', i), g(d, 'fc', i) + g(d, 'ec', i) * y])
                         for d in A.CM[17:] for y in Yall[i - 1]]
            for lv in lefts:
                if (R @ lv).min() < -1e-9 * np.abs(lv).max(): return False
        if i >= 1: R = A.extreme([np.array([[g(d, p + q, i) for q in A.ST] for p in A.ST]) @ r for r in R for d in A.CM[7:17]])
    return True
def thr(ns, tiers):
    lo, hi = 0.0, 1.0
    while not ok_restricted(ns, hi, tiers): lo, hi = hi, 2 * hi
    for _ in range(45):
        m = (lo + hi) / 2
        if ok_restricted(ns, m, tiers): hi = m
        else: lo = m
    return hi
for arg in sys.argv[1:]:
    ns = [int(x) for x in arg.split(",")]; L = len(ns) - 1; f = forms(ns)
    a1 = thr(ns, {L - 1}); a2 = thr(ns, set(range(L - 1)))
    print(ns, f"entry L-1: {a1:.4f}   entry <= L-2: {a2:.4f}   K_L {f[-1]:.4f}  max {max(f):.4f}", flush=True)
