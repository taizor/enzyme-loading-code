"""Asymptotic dominance in the explicit family: exponent eps_U of every Theorem-14 term from two scales s1, s2."""
import sys, mpmath as mp
from family_check import family
lam = 0.5
for nu, nd in [(1, 1), (2, 1), (1, 2), (2, 2), (1, 3), (3, 1), (2, 3), (3, 2), (1, 4)]:
    T = {}
    for s in (40, 80):
        out = []; family(nu, nd, lam, s, dps=400, terms_out=out)
        T[s] = {U: t for U, t in out}
    eps = {U: (mp.log(abs(T[80][U])) - mp.log(abs(T[40][U]))) / 40 for U in T[40] if T[40][U] != 0 and T[80][U] != 0}
    top = max(eps.values())
    lead = sorted([(float(v - top), U) for U, v in eps.items()], reverse=True)
    lead_set = [U for d, U in lead if d > -1e-6]
    gap = max(d for d, U in lead if d <= -1e-6)
    print(f"({nu},{nd}): {len(eps)} nonzero terms; leading exponent shared by {len(lead_set)}: "
          f"{[ [q for q in U if q in ('P',) or q.startswith('P:B')] for U in lead_set]}; gap to next = {-gap:.4f}·s", flush=True)
