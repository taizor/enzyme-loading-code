"""(I2) test for the X/PX split of tight chains.  For random sizes, W = W*_T (max of words and R_T), every prefix (left vector
x middle letters on tiers 1..p-1) and an X or PX tier at p: y = xi_p u/a (X) or eta_p u/a (PX), N = max(1, |y|); check that
max over words of the right path (tiers p..T-1, start value N) is <= W*_T.  Usage: split_I2.py T trials"""
import sys, pickle, itertools, random, numpy as np, sympy as sp
from casc_grammar2 import words, ev
T = int(sys.argv[1]); TR = int(sys.argv[2]); random.seed(1)
LV, _ = pickle.load(open(f"tight_T{max(T,3)}_bnd.pkl", "rb"))
Ws, n0s = sp.Symbol("W"), sp.Symbol("n0")
LF = [sp.lambdify((n0s, Ws), list(v)) for v in LV]
def Kw(w, ns):
    v = ns[0]; i = 1
    for x in w:
        if x == "d": v -= 1
        else:
            n = ns[i]; i += 1
            v = {"f": n * (v + 2), "g": (n + 1) * v + 2 * n, "m": (n + 1) * v, "f0": n * v}[x]
    return v
def Wwords(ns):
    return max(Kw(w, ns) for w in words(len(ns))) if len(ns) > 1 else ns[0] - 1
def Wstar(ns):
    L = len(ns); best = max(Kw(w, ns) for w in words(L)) if L > 1 else ns[0] - 1
    if L % 2 == 0 and L >= 2:
        Kr = Kw(("d", "m") + ("g", "m") * ((L - 2) // 2), ns); C = ns[0] ** 2 * np.prod([x + 1 for x in ns[1:]])
        b = Kr + ns[0] - 1; c = C - Kr * (ns[0] - 1); best = max(best, (b + (b * b + 4 * c) ** 0.5) / 2)
    return best
worst = 0; viol = 0
for tr in range(TR):
    ns = [random.randint(1, 6) for _ in range(T)]; W = Wstar(ns)
    for p in range(1, T - 1):
        right = ns[p + 1:]
        for l in LF:
            v0 = [float(x) for x in l(ns[0], W)]
            a = v0[0]
            if a == 0: continue
            us = {v0[0] + v0[1]}
            for t in range(1, p):          # F part only: u' = a - xi u (X), 2a - eta u (KX, PX)
                n = ns[t]; new = set()
                for u in us:
                    for s in (1, -1):
                        new.add(a - s * n * u); new.add(2 * a - (s * n + 1) * u); new.add(2 * a - s * n * u)
                us = new
            for u in us:
                for yv in (ns[p] * abs(u / a), ns[p] * abs(u / a)):   # |xi| = n (X), |eta| = n (PX)
                    N = max(1.0, yv); Wr = Wwords([N] + right)
                    r = Wr / W; worst = max(worst, r)
                    if r > 1 + 1e-9: viol += 1
print(f"T = {T}: worst ratio W*_right(N)/W*_T = {worst:.4f}, violations {viol}")
# diagnostics: worst cases at p = 1 per left vector
random.seed(2)
for tr in range(3):
    ns = [random.randint(1, 6) for _ in range(T)]; W = Wstar(ns)
    for li, l in enumerate(LF):
        v0 = [float(x) for x in l(ns[0], W)]; a = v0[0]
        if a == 0: continue
        u = v0[0] + v0[1]; N = max(1, ns[1] * abs(u / a)); Wr = Wwords([N] + ns[2:])
        if Wr > W + 1e-9: print(ns, li, LV[li], "u/a", u / a, "ratio", Wr / W)
