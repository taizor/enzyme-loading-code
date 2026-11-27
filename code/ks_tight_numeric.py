"""Numeric check of the tight-ring inequality on the generators, exact rationals: for random sizes, W = max_i K_i:
min over all generator combinations of V must be >= 0; at W = max K - 1/1000 some combination must be < 0 (sharpness).
Usage: ks_tight_numeric.py Tmax nsizes"""
import sys, random, itertools, pickle
from fractions import Fraction as Fr
import sympy as sp
Tmax = int(sys.argv[1]); NS = int(sys.argv[2]); random.seed(4)
n_, W_ = sp.symbols("n W")
GENS = [(1, n_, 0, 0), (W_ - n_ + 1, -n_ * (W_ + 1), 0, 0), (1, 1 - n_, 1, W_ - n_ + 1), (1, n_ + 1, 1, W_ + n_ + 1),
        (W_ - n_ + 1, -(n_ - 1) * (W_ + 1), W_ - n_ + 1, (W_ + 1) * (W_ - n_ + 1)), (W_ + 1, W_ * n_ + W_ + 1, W_ + 1, (W_ + 1) ** 2)]
LAST = pickle.load(open("ks_last_gens.pkl", "rb"))
gf = [sp.lambdify((n_, W_), list(g)) for g in GENS]; lf = [sp.lambdify((n_, W_), list(l)) for l in LAST]
def forms(ns):
    T = len(ns); eps = 0 if T % 2 else 1; out = []
    for i in range(T):
        P = 1
        for j in range(T):
            if j != i: P *= ns[j] + 1
        out.append(ns[i] * (P + eps) - 1)
    return out
def minV(ns, W):
    T = len(ns); L = T - 1; sig = 1 if T % 2 else -1
    parts = {(Fr(1), Fr(1), Fr(1), Fr(1))}
    for t in range(L):
        letters = {tuple(Fr(x) for x in g(ns[t], W)) for g in gf}
        parts = {tuple(p[k] * l[k] for k in range(4)) for p in parts for l in letters}
    lastl = {tuple(Fr(x) for x in l(ns[L], W)) for l in lf}
    return min(p[0] * l[0] + p[3] * l[3] + sig * (p[1] * l[1] + p[2] * l[2]) for p in parts for l in lastl)
bad = 0; sharp = 0; tot = 0
for T in range(2, Tmax + 1):
    for _ in range(NS):
        ns = [random.choice([1, 1, 2, 3, 5, 8, 20]) for _ in range(T)]
        M = max(forms(ns)); tot += 1
        v = minV(ns, Fr(M))
        if v < 0: bad += 1; print("NEGATIVE at W = max K:", T, ns, float(v))
        if minV(ns, Fr(M) - Fr(1, 1000)) < 0: sharp += 1
    print(f"T = {T}: done ({tot} sizes so far, {bad} negative at max K, {sharp} sharp)", flush=True)
