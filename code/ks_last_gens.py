"""Find a small set of last-tier letters generating the cone of all last letters (for n >= 1, W > n - 1), by LP at
many sample points: a letter is dropped if it is a nonnegative combination of the kept ones at every sample."""
import pickle, sympy as sp, numpy as np, random
from scipy.optimize import linprog
d = pickle.load(open("ks_letters.pkl", "rb")); n, W = sp.symbols("n W")
LET = sorted(d["last"], key=str); F = [sp.lambdify((n, W), list(l)) for l in LET]
random.seed(2)
pts = [(nv, nv - 1 + s) for nv in (1, 2, 3, 5, 8, 13, 30) for s in (1e-3, 0.3, 1, 2, 5, 20, 100, 1e3, 1e5)]
vals = [np.array([f(nv, Wv) for f in F], float) for nv, Wv in pts]
def in_cone(i, keep):
    for V in vals:
        A = V[keep].T; b = V[i]
        if np.allclose(b, 0): continue
        r = linprog(np.zeros(len(keep)), A_eq=A, b_eq=b, bounds=[(0, None)] * len(keep), method="highs")
        if r.status != 0: return False
    return True
keep = list(range(len(LET)))
# greedy: try to drop letters, most 'complex' first
order = sorted(range(len(LET)), key=lambda i: -len(str(LET[i])))
for i in order:
    trial = [k for k in keep if k != i]
    if in_cone(i, trial): keep = trial
print(len(LET), "->", len(keep))
for k in keep: print("  ", [sp.factor(x) for x in LET[k]])
pickle.dump([LET[k] for k in keep], open("ks_last_gens.pkl", "wb"))
