"""Tight-chain values with descriptions: (left index, middle letters, right index) -> value (sympy) and certifying words.
Usage: tight_data.py T out.pkl"""
import sys, pickle, itertools, sympy as sp
from casc_grammar2 import words, ev
T = int(sys.argv[1]); L = T - 2
W = sp.Symbol("W"); n = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); t = sp.Symbol("t")
LV, RV = pickle.load(open(f"tight_T{T}_bnd.pkl", "rb"))
def mid(k, s, tt):
    nn = n[tt]; xi = s * nn if k != "PX" else s * nn - 1
    if k == "X": return sp.Matrix([[1, -xi, 0, 0], [0, -xi, 0, 0], [0] * 4, [0] * 4])
    if k == "KX": return sp.Matrix([[1, -xi, 0, 0], [0, -(xi + 1), 0, 0], [0, 0, -1, xi], [0, 0, 0, W + xi + 1]])
    return sp.Matrix([[1, -xi, 1, W - xi], [0, -(xi + 1), 0, -(xi + 1)], [0] * 4, [0] * 4])
LET = [(k, s) for k in ("X", "KX", "PX") for s in (1, -1)]
WS = words(T); KW = [sp.expand(ev(w, list(n))) for w in WS]
sub = {n[i]: 1 + m[i] for i in range(T)}
def certs(g):
    out = []
    for j, K in enumerate(KW):
        e = sp.expand(g.subs(W, K + t).subs(sub))
        if e == 0 or all(c >= 0 for c in sp.Poly(e, *m, t).coeffs()): out.append(j)
    return out
rec = []
for li, l in enumerate(LV):
    for seq in itertools.product(LET, repeat=L):
        v = sp.Matrix([l])
        for tt, (k, s) in enumerate(seq): v = v * mid(k, s, tt + 1)
        for ri, r in enumerate(RV):
            g = sp.expand((v * sp.Matrix(r))[0])
            if g == 0: continue
            rec.append((li, seq, ri, g, certs(g)))
pickle.dump((WS, rec), open(sys.argv[2], "wb"))
print(len(rec), "values")
