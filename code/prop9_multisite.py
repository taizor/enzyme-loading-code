"""Proposition 9 is stated for single-site cycles: an exact rational steady state of a 3-site cycle and a single cycle
sharing their phosphatase with the wrong sign at loadings 1, 1/100 and 1/250 (the 3-site cycle alone has threshold 1/2,
Theorem 4), and the same construction for two single cycles, which has the stable sign.
Reversible two-step mechanism S + Enz <-> Enz:S <-> S' + Enz; every rung carries the same net flux, so the state is
steady; rate constants follow from the one-way fluxes and the concentrations.  Exact rational arithmetic (sympy)."""
import sympy as sp, itertools, sys
R = sp.Rational
def build(conc, fl):
    sp_names = list(conc)
    idx = {s: i for i, s in enumerate(sp_names)}
    rx = []  # (reactants, products, fwd, bwd)
    def add(r, p, f, b): rx.append((r, p, f, b))
    for (enz, s, t, fA, bA) in fl:
        c = f"{enz}:{s}"
        add([s, enz], [c], fA, bA); add([c], [t, enz], fA, bA)
    N = len(sp_names); M = len(rx)
    S = sp.zeros(N, M); Jac = sp.zeros(N, N)
    for k, (r, p, f, b) in enumerate(rx):
        for x in r: S[idx[x], k] -= 1
        for x in p: S[idx[x], k] += 1
    # steady state check
    net = sp.Matrix([f - b for (_, _, f, b) in rx]); assert S * net == sp.zeros(N, 1), "not steady"
    for k, (r, p, f, b) in enumerate(rx):
        for x in r: Jac[:, idx[x]] += S[:, k] * f / conc[x]
        for x in p: Jac[:, idx[x]] -= S[:, k] * b / conc[x]
    r = S.rank()
    B = S.columnspace(); Q = sp.Matrix.hstack(*B)
    Mr = (Q.T * Q).inv() * Q.T * Jac * Q
    return r, (-1) ** r * Mr.det(), sp_names
A = ["A0", "A1", "A2", "A3"]
def load(conc, e): return sum(v for k, v in conc.items() if k.startswith(e + ":")) / conc[e]
fk, bk = R(101, 100), R(1, 100)          # one-way fluxes of every reaction: forward 101/100, backward 1/100
# (1) a 3-site cycle A (kinase E) and a single cycle B (kinase F) sharing the phosphatase P
c = {"E": R(51, 50), "F": R(1), "P": R(10), "A0": R(1, 100), "A1": R(1, 100), "A2": R(1, 100), "A3": R(10), "B0": R(1), "B1": R(1)}
for (enz, s) in [("E", "A1"), ("E", "A2"), ("P", "A1"), ("P", "A2"), ("P", "A3"), ("F", "B0"), ("P", "B1")]:
    c[f"{enz}:{s}"] = R(1, 100)
c["E:A0"] = R(1)
fl = [x for i in range(3) for x in (("E", A[i], A[i + 1], fk, bk), ("P", A[i + 1], A[i], fk, bk))]
fl += [("F", "B0", "B1", fk, bk), ("P", "B1", "B0", fk, bk)]
r, D, _ = build(c, fl)
print(f"3-site + single, shared P: loadings E {load(c, 'E')}, F {load(c, 'F')}, P {load(c, 'P')}; r = {r}; (-1)^r det M = {D}")
print(f"3-site + single: wrong sign with every loading <= 1: {D < 0 and max(load(c, e) for e in 'EFP') <= 1}")
# (2) the same construction with two single cycles (Proposition 9): stable sign
c2 = {"E": R(1), "F": R(1), "P": R(10), "A0": R(1, 100), "A1": R(10), "B0": R(1), "B1": R(1), "E:A0": R(1), "P:A1": R(1, 100), "F:B0": R(1, 100), "P:B1": R(1, 100)}
fl2 = [("E", "A0", "A1", fk, bk), ("P", "A1", "A0", fk, bk), ("F", "B0", "B1", fk, bk), ("P", "B1", "B0", fk, bk)]
r2, D2, _ = build(c2, fl2)
print(f"single + single, shared P: loadings E {load(c2, 'E')}, F {load(c2, 'F')}, P {load(c2, 'P')}; r = {r2}; stable sign: {D2 > 0}")
