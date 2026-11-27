"""Threshold from DEAD words only (K never entered, or killed afterwards): the f/e ratio IFS with dead/alive bookkeeping
(as ks_yranges.py) and the last-letter condition fb + eb*y >= 0.  Compared with the rule's forms K_i.
Usage: ks_dead_thr.py T count seed"""
import sys, random, pickle, sympy as sp
from ks_tletters import STATES, W, n
from ks_rule import forms
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}
FIRST, MID, LAST = (pickle.load(open(f"ks_tgens_{x}.pkl", "rb")) for x in ("first", "mid", "last"))
def compile_(Ld):
    d = {}
    for (a, b), e in Ld.items(): d[nm[a] + nm[b]] = sp.lambdify((n, W), e)
    return d
CF, CM, CL = ([compile_(L) for L in G] for G in (FIRST, MID, LAST))
def dead_ok(ns, Wv):
    T = len(ns); L = T - 1; g = lambda d, k, t: d[k](ns[t], Wv) if k in d else 0.0
    Y = {"dead": [], "alive": []}
    for k, d in enumerate(CF):
        ff = g(d, 'ff', 0)
        if ff == 0: continue
        Y["dead" if k in (1, 2) else "alive"].append(g(d, 'fe', 0) / ff)
    for t in range(1, L):
        new = {"dead": [], "alive": []}
        for st in Y:
            if not Y[st]: continue
            ends = (min(Y[st]), max(Y[st]))
            for k, d in enumerate(CM):
                ff = g(d, 'ff', t)
                if ff == 0: continue
                a, b = g(d, 'fe', t) / ff, g(d, 'ee', t) / ff
                tgt = "alive" if k >= 17 else ("dead" if k < 7 else st)
                new[tgt] += [a + b * y for y in ends]
        Y = new
    lo, hi = min(Y["dead"]), max(Y["dead"])
    return all(g(d, 'fb', L) + g(d, 'eb', L) * y >= -1e-9 for d in CL for y in (lo, hi))
def thr(ns):
    lo, hi = 0.0, 1.0
    while not dead_ok(ns, hi): lo, hi = hi, 2 * hi
    for _ in range(50):
        m = (lo + hi) / 2
        if dead_ok(ns, m): hi = m
        else: lo = m
    return hi
if __name__ == "__main__":
    T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); random.seed(SEED)
    sizes = [[1] * T] + [[random.randint(1, 4) for _ in range(T)] for _ in range(CNT)]
    for ns in sizes:
        f = forms(ns); d = thr(ns); m = max(f)
        print(ns, f"dead {d:.4f}  rule {m:.4f}  argmax i = {f.index(m)}  {'EQUAL' if abs(d - m) < 1e-6 * m else ('BELOW' if d < m else 'ABOVE!')}")
