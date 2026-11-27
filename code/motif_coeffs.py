"""-det(L X R~) for the shared-phosphatase motif in effective positions, expanded in the concentrations with
x_E1 = u1 + W X_E1, x_P = uP + W X_P, x_K = uK + W X_KB.  Coefficients: polynomials in rung coordinates and W."""
import sys, pickle, sympy as sp_
from face_gen import motif
from famlaws import build_ext
W = sp_.Symbol("W")
def build(nu, nd):
    conv, A, B, K = motif(nu, nd); crn, sp = build_ext(conv)
    D = sp_.symbols(f"D0:{nu}"); al = sp_.symbols(f"al0:{nu}"); be = sp_.symbols(f"be0:{nu}")
    E = sp_.symbols(f"E0:{nd}"); ga = sp_.symbols(f"ga0:{nd}"); ep = sp_.symbols(f"ep0:{nd}")
    a = [0]; 
    for i in range(nu): a.append(a[-1] + D[i])
    p = [a[i] + al[i] for i in range(nu)]; q = [a[i] + be[i] for i in range(nu)]
    bs = [0]
    for k in range(nd): bs.append(bs[-1] + E[k])
    pb = [bs[k] + ga[k] for k in range(nd)]; qb = [bs[k] + ep[k] for k in range(nd)]
    T = {"E1": sp_.Matrix([[1, 0, 0, 0]]), "P": sp_.Matrix([[1, -1, 0, 0]])}
    for i in range(nu + 1): T[A[i]] = sp_.Matrix([[-1, a[i], 1, 0]])
    for i in range(nu): T[f"E1:{A[i]}"] = sp_.Matrix([[0, p[i], 1, 0]]); T[f"P:{A[i+1]}"] = sp_.Matrix([[0, q[i], 1, 0]])
    zK = T[K]; D2 = zK - T["P"]; uB = sp_.Matrix([[0, 0, 0, 1]])
    for k in range(nd + 1): T[B[k]] = -zK + bs[k] * D2 + uB
    for k in range(nd): T[f"{K}:{B[k]}"] = pb[k] * D2 + uB; T[f"P:{B[k+1]}"] = qb[k] * D2 + uB
    xs = {s: sp_.Symbol("x_" + s.replace(":", "_")) for s in sp}
    XE1 = sum(xs[s] for s in sp if s.startswith("E1:")); XP = sum(xs[s] for s in sp if s.startswith("P:")); XK = sum(xs[s] for s in sp if s.startswith(K + ":"))
    u1, uP, uK = sp_.symbols("u_1 u_P u_K")
    val = dict(xs); val["E1"] = u1 + W * XE1; val["P"] = uP + W * XP; val[K] = uK + W * XK
    rows = []
    for law in range(4):
        row = sp_.zeros(1, 4)
        for s in sp:
            parts = s.split(":")
            c = [("E1" in parts), ("P" in parts), sum(1 for t in parts if t in A), sum(1 for t in parts if t in B)][law]
            if c: row += int(c) * val[s] * T[s]
        rows.append(row)
    M = sp_.Matrix.vstack(*rows)
    P = sp_.expand(-M.det(method="berkowitz"))
    conc = [v for k, v in val.items() if k not in ("E1", "P", K)] + [u1, uP, uK]
    return P, conc, dict(D=D, al=al, be=be, E=E, ga=ga, ep=ep)
if __name__ == "__main__":
    nu, nd = int(sys.argv[1]), int(sys.argv[2])
    P, conc, syms = build(nu, nd)
    poly = sp_.Poly(P, *conc)
    terms = [(m, sp_.factor(c)) for m, c in poly.terms()]
    print(f"({nu},{nd}): {len(terms)} concentration monomials")
    pickle.dump((nu, nd, [str(v) for v in conc], [(m, str(c)) for m, c in terms]), open(f"cache_motifcoef_{nu}_{nd}.pkl", "wb"))
    for m, c in (terms[:60] if len(sys.argv) > 3 else []):
        print("  ", "*".join(f"{str(v)}^{e}" if e > 1 else str(v) for v, e in zip(conc, m) if e), ":", c)
