"""Thresholds of the three tail families F1, F2, F3 of the tail-rise class (all tails of the family, all single-variable
prefixes, brute force), compared with the roots of the forms of Conjecture 64:
 F1 (L-1: C0+C1, L: C0+FC, and mirror) vs max_{i <= L-2} W_i;  F3 (L-1: C1+X, L: C0+FC, mirror) vs W_{L-1};
 F2 (L-1: C0+C1, L: FC+X, mirror) vs the last-tier form(s).   Usage: ksp_famthr.py T nsizes [nmax] [seed]"""
import sys, random, numpy as np, sympy as sp
_a = sys.argv[:]; T = int(_a[1]); NSZ = int(_a[2]); NMAX = int(_a[3]) if len(_a) > 3 else 3; SEED = int(_a[4]) if len(_a) > 4 else 1
sys.argv = ["x", ",".join(["1"] * T)]
import ksp_tighttails as K
from ksp_rule import all_forms
A, B = K.A, K.B; L = T - 1
kinds = lambda name: frozenset(name.split(":")[0].split("+"))
FAM = {"F1": [({"C0", "C1"}, {"C0", "FC"}), ({"C0", "FC"}, {"C0", "C1"})],
       "F2": [({"C0", "C1"}, {"FC", "X"}), ({"C0", "FC"}, {"C1", "X"})],
       "F3": [({"C1", "X"}, {"C0", "FC"}), ({"FC", "X"}, {"C0", "C1"})]}
def fam_min(ns, Wv, fam):
    V = [A.mat(e, ns[0], Wv, 1, 9)[0] for _, e in K.FIRST]
    Vm = np.array([v for v in V if np.abs(v).max() > 0])
    for t in range(1, L - 1):
        Vm = np.vstack([Vm @ A.mat(e, ns[t], Wv) for _, e in K.MID]); Vm = Vm[np.abs(Vm).max(axis=1) > 0]
    Va = np.abs(Vm); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    worst = np.inf
    for rn, e in K.RISE:
        cols = [k for k, ln in enumerate(K.LASTN) if any(kinds(rn) == a and kinds(ln) == b for a, b in FAM[fam])]
        if not cols: continue
        Rm = (A.mat(e, ns[L - 1], Wv) @ c2[cols].T).T
        P = Vm @ Rm.T; Q = Va @ np.abs(Rm.T); Q[Q == 0] = 1; worst = min(worst, (P / Q).min())
    return worst
def roots(ns):
    r = []
    for b, d in all_forms([sp.Integer(x) for x in ns]):
        b, d = float(b), float(d); p, q = 2 - b, 1 - 2 * b + d; r.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return r
random.seed(SEED)
for _ in range(NSZ):
    ns = [random.randint(1, NMAX) for _ in range(T)]; r = roots(ns); Ws = max(r); out = []
    exp = {"F1": max(r[:L - 1]), "F3": r[L - 1], "F2": max(r[L:])}
    for fam in ("F1", "F2", "F3"):
        lo, hi = 0.5, 2 * Ws
        for _ in range(45):
            m = (lo + hi) / 2
            if fam_min(ns, m, fam) >= -1e-9: hi = m
            else: lo = m
        out.append(f"{fam}: {hi:.4f} vs {exp[fam]:.4f} ({'=' if abs(hi - exp[fam]) < 1e-6 * hi else 'DIFF'})")
    print(f"n = {ns}: " + ";  ".join(out), flush=True)
