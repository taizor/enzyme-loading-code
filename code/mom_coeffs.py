"""-det(moment matrix) for the reversible n-site cycle with x_E = u_E + W X_E, x_F = u_F + W X_F, expanded in the
concentrations; coefficients are polynomials in the positions p_i = P(E:S_i), q_i = P(F:S_{i+1}), s_k = P(S_k) and W."""
import sys, sympy as sp_
from collections import defaultdict
n = int(sys.argv[1]); W = sp_.Symbol("W")
WE, WF = (sp_.symbols("W_E W_F") if len(sys.argv) > 2 else (W, W))
C = sp_.symbols(f"C0:{n}"); D = sp_.symbols(f"D0:{n}"); S = sp_.symbols(f"S0:{n+1}"); uE, uF = sp_.symbols("u_E u_F")
p = sp_.symbols(f"p0:{n}"); q = sp_.symbols(f"q0:{n}"); s = sp_.symbols(f"s0:{n+1}")
XE, XF, XS = sum(C), sum(D), sum(S)
mE = sum(a * b for a, b in zip(C, p)); mF = sum(a * b for a, b in zip(D, q)); mS = sum(a * b for a, b in zip(S, s))
xE, xF = uE + WE * XE, uF + WF * XF
Mt = sp_.Matrix([[xE, mE, XE], [xF, mF - xF, XF], [-XS, mS + mE + mF, XS + XE + XF]])
P = sp_.expand(-Mt.det())
poly = sp_.Poly(P, *C, *D, *S, uE, uF)
groups = defaultdict(list)
names = [str(v) for v in (*C, *D, *S, uE, uF)]
for mon, cf in poly.terms():
    key = "".join(sorted(nm[0] if nm[0] != "u" else nm for nm, e in zip(names, mon) for _ in range(e)))
    groups[key].append((mon, sp_.factor(cf)))
for key, lst in sorted(groups.items()):
    print(f"[{key}] {len(lst)} monomials; e.g.")
    for mon, cf in lst[:3]:
        print("     ", "*".join(f"{nm}^{e}" if e > 1 else nm for nm, e in zip(names, mon) if e), ":", cf)
