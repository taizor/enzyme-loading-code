"""Validate the universal formulas (univ_coef.py) against the full-network position coefficients (motif_coeffs.py cache)."""
import sys, pickle, re, sympy as sp
from univ_coef import coefficient, canon, W, kap, pos
nu, nd = int(sys.argv[1]), int(sys.argv[2])
_, _, conc, terms = pickle.load(open(f"cache_motifcoef_{nu}_{nd}.pkl", "rb"))
U = {m for m, _ in pickle.load(open("univ_formulas.pkl", "rb"))}
D = sp.symbols(f"D0:{nu}"); al = sp.symbols(f"al0:{nu}"); be = sp.symbols(f"be0:{nu}")
E = sp.symbols(f"E0:{nd}"); ga = sp.symbols(f"ga0:{nd}"); ep = sp.symbols(f"ep0:{nd}")
a = [sp.Integer(0)]
for i in range(nu): a.append(a[-1] + D[i])
b = [sp.Integer(0)]
for k in range(nd): b.append(b[-1] + E[k])
K = f"A{nu}"
def var(name):
    if name in ("u_1", "u_P", "u_K"): return {"u_1": "u1", "u_P": "uP", "u_K": "uK"}[name], {}
    s = name[2:]
    if m := re.fullmatch(r"A(\d+)", s): i = int(m[1]); return ("A", s), {pos(("A", s)): a[i]}
    if m := re.fullmatch(r"E1_A(\d+)", s): i = int(m[1]); return ("EA", s), {pos(("EA", s)): a[i] + al[i]}
    if m := re.fullmatch(r"P_A(\d+)", s): i = int(m[1]) - 1; return ("PA", s), {pos(("PA", s)): a[i] + be[i]}
    if m := re.fullmatch(r"B(\d+)", s): k = int(m[1]); return ("B", s), {pos(("B", s)): b[k]}
    if m := re.fullmatch(rf"{K}_B(\d+)", s): k = int(m[1]); return ("KB", s), {pos(("KB", s)): b[k] + ga[k]}
    if m := re.fullmatch(r"P_B(\d+)", s): k = int(m[1]) - 1; return ("PB", s), {pos(("PB", s)): b[k] + ep[k]}
    raise ValueError(name)
loc = {str(v): v for v in list(D) + list(al) + list(be) + list(E) + list(ga) + list(ep)}; loc["W"] = W
bad = 0; seen = set()
for m, c in terms:
    mono = []; sub = {kap: a[nu]}
    for i, e in enumerate(m):
        for _ in range(e):
            v, s = var(conc[i]); mono.append(v); sub.update(s)
    mono = tuple(mono)
    cu = coefficient(mono).subs(sub)
    if sp.expand(cu - sp.sympify(c, locals=loc)) != 0: bad += 1
    if canon(mono) not in U: bad += 1
    seen.add(canon(mono))
print(f"({nu},{nd}): {len(terms)} monomials checked, mismatches {bad}; patterns realised {len(seen)} of {len(U)}")
