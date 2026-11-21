"""Builds ksp_tail_V.pkl, the canonical tail V of the main last form for even T (see ksp_V_checks.py), as a level-1 right
vector at the cut L-3, symbolic in a = n_{L-2}, b = n_{L-1}, c = n_L and W:
tier L-2: C0 (a,0) + C1 (0,0), kappa (0,0);  tier L-1: C0 (b,0), kappa (0,b);  tier L: FC (c,0) + X (0,0).
Usage: ksp_tail_V_build.py   (needs ksp_vletters.pkl)"""
import pickle, sympy as sp
import ksp_tletters as TL
from ksp_tails_sym import find, L1, L2, names, LET, W, n
a, b, c = sp.symbols("a b c")
rise = find("mid", {"C0": (1, 0), "C1": (0, 0), "kappa": (0, 0)})
mid = find("mid", {"C0": (1, 0), "kappa": (0, 1)})
last = find("last", {"FC": (1, 0), "X": (0, 0)})
col = {s: last[(s, TL.FINAL)].subs(n, c) for s in L2 if (s, TL.FINAL) in last}
col2 = {s: sum(mid[(s, t)].subs(n, b) * col[t] for t in L2 if (s, t) in mid and t in col) for s in L2}
r = [sp.factor(sum(rise[(s, t)].subs(n, a) * col2[t] for t in L2 if (s, t) in rise)) for s in L1]
pickle.dump(r, open("ksp_tail_V.pkl", "wb")); print("== V")
for nm, x in zip(names, r): print(f"   {nm:5s} = {x}")
