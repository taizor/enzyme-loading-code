"""Split every tight-chain hull vertex value g = l M_1..M_L r into its F-part (paths that never use e1: states FY, FV only)
and its E-part (g - F), at random integer sizes and W = W* (1 + eps), W* = max(words, R_T for even T).
Reports: min of g, F, E (scaled), and whether E >= 0 / F >= 0 always.  Exact rationals.  Usage: fe_split.py T [nsizes]"""
import sys, pickle, itertools, random
from fractions import Fraction as Fr
import sympy as sp
from casc_grammar2 import words, ev
T = int(sys.argv[1]); NS = int(sys.argv[2]) if len(sys.argv) > 2 else 6; L = T - 2
LV, RV = pickle.load(open(f"tight_T{T}_bnd.pkl", "rb"))
n = sp.symbols(f"n0:{T}"); W = sp.Symbol("W")
LF = [sp.lambdify((n[0], W), list(v)) for v in LV]; RF = [sp.lambdify((n[T - 1], W), list(v)) for v in RV]
WL = words(T); KF = [sp.lambdify(n, ev(w, list(n))) for w in WL]
def Wstar(ns):
    k = max(Fr(f(*ns)) for f in KF)
    if T % 2 == 0:
        Kr = ev(("d", "m") + ("g", "m") * ((T - 2) // 2), list(ns)); C = ns[0] ** 2
        for x in ns[1:]: C *= x + 1
        B = Kr + ns[0] - 1; R = (B + (B * B - 4 * (Kr * (ns[0] - 1) - C)) ** 0.5) / 2   # root of (W-Kr)(W-n0+1) - C
        k = max(k, Fr(R).limit_denominator(10 ** 9))
    return k
def mid(kind, s, nn, Wv):
    xi = s * nn if kind != "PX" else s * nn - 1
    if kind == "X": return [[1, -xi, 0, 0], [0, -xi, 0, 0], [0] * 4, [0] * 4]
    if kind == "KX": return [[1, -xi, 0, 0], [0, -(xi + 1), 0, 0], [0, 0, -1, xi], [0, 0, 0, Wv + xi + 1]]
    return [[1, -xi, 1, Wv - xi], [0, -(xi + 1), 0, -(xi + 1)], [0] * 4, [0] * 4]
LET = [(k, s) for k in ("X", "KX", "PX") for s in (1, -1)]
random.seed(3); stats = dict(gneg=0, Fneg=0, Eneg=0, tot=0, Eneg_ex=None, Fneg_ex=None)
for trial in range(NS):
    ns = [random.randint(1, 4) for _ in range(T)]
    for eps in (Fr(1, 10 ** 6), Fr(1, 10)):
        Wv = Wstar(ns) * (1 + eps)
        Ls = [[Fr(x) if not isinstance(x, float) else Fr(x).limit_denominator(10**12) for x in f(ns[0], Wv)] for f in LF]
        Rs = [[Fr(x) if not isinstance(x, float) else Fr(x).limit_denominator(10**12) for x in f(ns[T - 1], Wv)] for f in RF]
        for seq in itertools.product(LET, repeat=L):
            Ms = [mid(k, s, ns[t + 1], Wv) for t, (k, s) in enumerate(seq)]
            for li, l in enumerate(Ls):
                v = l[:]; vF = l[:2] + [0, 0]
                for M in Ms:
                    v = [sum(v[i] * M[i][j] for i in range(4)) for j in range(4)]
                    vF = [sum(vF[i] * M[i][j] for i in range(2)) for j in range(2)] + [0, 0]
                for ri, r in enumerate(Rs):
                    g = sum(a * b for a, b in zip(v, r)); F = sum(a * b for a, b in zip(vF, r)); E = g - F
                    stats["tot"] += 1
                    if g < 0: stats["gneg"] += 1
                    if F < 0:
                        stats["Fneg"] += 1
                        if stats["Fneg_ex"] is None: stats["Fneg_ex"] = (ns, float(eps), li, seq, ri, float(F), float(E))
                    if E < 0:
                        stats["Eneg"] += 1
                        if stats["Eneg_ex"] is None: stats["Eneg_ex"] = (ns, float(eps), li, seq, ri, float(F), float(E))
print(f"T = {T}: {stats}")
