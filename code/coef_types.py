"""Classify the position coefficients of (nu, nd): W-degree, and which can be negative at some vertex for W >= 1."""
import sys, itertools, numpy as np, sympy as sp_
from collections import Counter
from motif_vertex2 import load, FWD, BWD
nu, nd = int(sys.argv[1]), int(sys.argv[2]); W = sp_.Symbol("W")
conc, terms, allv, uniq, F, bad = load(nu, nd)
VX = sorted(set(FWD) | set(BWD))
V = np.array([[v for vert in c for v in vert] for c in itertools.product(VX, repeat=nu + nd)], float)
loc = {str(v): v for v in allv}; loc["W"] = W
mono_of = {}
for m, c in terms: mono_of.setdefault(str(sp_.sympify(c, locals=loc)), []).append(m)
deg = Counter(); crit = []
for ci, c in enumerate(uniq):
    d = sp_.Poly(c, W).degree(); deg[d] += 1
    worst = 0
    for Wv in (1.0, 2.0, 4.0):
        o = np.broadcast_to(np.asarray(F(Wv, *V.T)[ci], float), (len(V),))
        worst = min(worst, o.min())
    if worst < -1e-9:
        ms = mono_of[str(c)][:1]
        crit.append((d, "*".join(conc[k] + (f"^{e}" if e > 1 else "") for k, e in enumerate(ms[0]) if e), sp_.factor(c)))
print("W-degree histogram:", dict(deg), "; can be negative for some W in {1,2,4}:", len(crit))
for d, mname, c in sorted(crit, key=lambda t: t[0])[:40]: print(f"  deg {d}  {mname}:  {c}")
