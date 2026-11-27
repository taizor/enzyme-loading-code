"""Critical grammar words for T tiers (odd T: no reversed quadratic): (1) drop words dominated coefficientwise in m = n - 1
by another word; (2) for each remaining word find a size where it is the UNIQUE maximum over all words (random and
structured grids, numpy); report words never found.  Usage: python3 words_crit.py T [samples]"""
import sys, itertools, numpy as np, sympy as sp
from casc_grammar2 import words, ev
T = int(sys.argv[1]); NS = int(sys.argv[2]) if len(sys.argv) > 2 else 400000
n = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); sub = {n[i]: 1 + m[i] for i in range(T)}
WL = words(T); K = [sp.expand(ev(w, list(n))) for w in WL]
import flint
_ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)), "lex"); _G = _ctx.gens()
def _fl(e): return eval(str(sp.expand(e.subs(sub))).replace("^", "**"), {}, {f"m{i}": _G[i] for i in range(T)}) + 0 * _G[0]
_KF = None
def nonneg(e): return all(int(c) >= 0 for c in e.coeffs())
KF = [_fl(k) for k in K]
dom = {}
for i, w in enumerate(WL):
    for j in range(len(WL)):
        if i != j and nonneg(KF[j] - KF[i]) and not (nonneg(KF[i] - KF[j]) and j > i): dom[i] = j; break
cand = [i for i in range(len(WL)) if i not in dom]
print(f"T = {T}: {len(WL)} words, {len(cand)} not dominated coefficientwise")
f = sp.lambdify(n, sp.Matrix([K[i] for i in range(len(WL))]), "numpy")
rng = np.random.default_rng(1)
pts = [rng.integers(1, 6, size=(NS, T)), rng.integers(1, 13, size=(NS, T))]
big = rng.integers(1, 4, size=(NS, T)); idx = rng.integers(0, T, NS); big[np.arange(NS), idx] = rng.integers(5, 40, NS); pts.append(big)
big2 = rng.integers(1, 4, size=(NS, T)); for_ = rng.integers(0, T, (NS, 2)); big2[np.arange(NS), for_[:, 0]] = rng.integers(4, 30, NS); big2[np.arange(NS), for_[:, 1]] = rng.integers(4, 30, NS); pts.append(big2)
found = {}
for P in pts:
    V = np.array(f(*[P[:, k].astype(float) for k in range(T)]), dtype=float).reshape(len(WL), -1)
    srt = np.sort(V, axis=0); top = V.argmax(axis=0); uniq = srt[-1] > srt[-2] + 1e-9
    for i in cand:
        if i in found: continue
        hit = np.where(uniq & (top == i))[0]
        if len(hit): found[i] = tuple(int(x) for x in P[hit[0]])
for i in cand:
    print(f"  {' '.join(WL[i]):18s} {'unique max at ' + str(found[i]) if i in found else 'NEVER the unique max in the samples'}")
for i, j in dom.items(): print(f"  dominated: {' '.join(WL[i]):18s} <= {' '.join(WL[j])}")
print(f"critical: {len(found)}")
