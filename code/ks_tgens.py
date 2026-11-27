"""Cone generators of the 6x6 vertex letters (every-tier sharing), per tier type, by LP at sample points (n, W > n - 1):
a letter is dropped if it is a nonnegative combination of the kept ones at every sample.  Usage: ks_tgens.py typ"""
import sys, pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
from ks_tletters import STATES, W, n
typ = sys.argv[1]; IDX = {s: i for i, s in enumerate(STATES)}
LET = pickle.load(open("ks_tletters_vert.pkl", "rb"))[typ]
F = []
for Ld in LET:
    F.append([(IDX[a] * 6 + IDX[b], sp.lambdify((n, W), e)) for (a, b), e in Ld.items()])
pts = [(nv, nv - 1 + s) for nv in (1, 2, 3, 5, 9) for s in (1e-3, 0.5, 1, 3, 10, 50, 1e3)]
VALS = []
for nv, Wv in pts:
    A = np.zeros((len(F), 36))
    for i, f in enumerate(F):
        for k, g in f: A[i, k] = g(nv, Wv)
    VALS.append(A)
def in_cone(i, keep):
    for A in VALS:
        b = A[i]
        if np.allclose(b, 0): continue
        r = linprog(np.zeros(len(keep)), A_eq=A[keep].T, b_eq=b, bounds=[(0, None)] * len(keep), method="highs")
        if r.status != 0: return False
    return True
keep = list(range(len(F)))
order = sorted(range(len(F)), key=lambda i: -len(str(LET[i])))
for i in order:
    trial = [k for k in keep if k != i]
    if in_cone(i, trial): keep = trial
print(typ, len(F), "->", len(keep), flush=True)
pickle.dump([LET[k] for k in keep], open(f"ks_tgens_{typ}.pkl", "wb"))
