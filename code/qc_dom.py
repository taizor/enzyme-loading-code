"""Composites c of comp_words: Q_c(W) = (W - K_c(n0))(W - n0 + 1) - alpha_c n0^2 (alpha_c = product of tier multipliers).
For each c: T-words w with Q_c(K_w + t) >= 0 coefficientwise in (m, t); for even T also Q_c - Q_T >= 0 at W = K_rev + t
(then Q_c >= Q_T >= 0 above R_T).  Usage: qc_dom.py Tmax"""
import sys, sympy as sp
from casc_grammar2 import words
from comp_words import composites
MUL = {"f": lambda n: n, "g": lambda n: n + 1, "m": lambda n: n + 1, "f0": lambda n: n}
def K(w, ns):
    v = ns[0]; i = 1
    for x in w:
        if x == "d": v = v - 1
        else:
            n = ns[i]; i += 1; v = {"f": n * (v + 2), "g": (n + 1) * v + 2 * n, "m": (n + 1) * v, "f0": n * v}[x]
    return v
bad = 0
for T in range(3, int(sys.argv[1]) + 1):
    m = sp.symbols(f"m0:{T}"); t, W = sp.symbols("t W"); n = [1 + x for x in m]
    nn = lambda e: all(co >= 0 for co in sp.Poly(sp.expand(e), *m, t).coeffs()) if sp.expand(e) != 0 else True
    if T % 2 == 0:
        wr = ("d", "m") + ("g", "m") * ((T - 2) // 2); Kr = K(wr, n); pr = 1
        for k in range(1, T): pr *= n[k] + 1
        QT = sp.expand((W - Kr) * (W - n[0] + 1) - n[0] ** 2 * pr)
    for c in composites(T):
        al = 1; i = 1
        for x in c:
            if x != "d": al *= MUL[x](n[i]); i += 1
        Q = sp.expand((W - K(c, n)) * (W - n[0] + 1) - al * n[0] ** 2)
        ok = None
        for w in words(T):
            if nn(Q.subs(W, K(w, n) + t)): ok = " ".join(w); break
        if ok is None and T % 2 == 0 and nn((Q - QT).subs(W, Kr + t)): ok = "Q_T"
        if ok is None: bad += 1
        print(T, " ".join(c), "->", ok, flush=True)
print("NOT DOMINATED:", bad)
