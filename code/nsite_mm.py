"""Michaelis-Menten n-site cycle: binding reversible (unbinding rate b_r, binding rate b_r + l), catalysis irreversible
(rate l), l = l_i the cycling flux at site i.  J = M X^{-1} with M = sum_r S_r (f_r nu_+r - b_r nu_-r)^T, so
(-1)^r e_r(J) prod x = (-1)^r sum_{|T|=3} det M[~T,~T] prod_{j in T} x_j, x_E = u_E + W sum E-complexes (same for F).
Reports every coefficient (a polynomial in W) that has a negative W-coefficient and its largest positive root."""
import sys, time, itertools, sympy as sp_
from collections import defaultdict
from sympy.polys.matrices import DomainMatrix
from famlaws import build_ext
W = sp_.Symbol("W")
def build(n, mm=True):
    conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
    crn, sp = build_ext(conv); N, R = crn.nu_p.shape
    ls = sp_.symbols(f"l0:{n}"); bs = sp_.symbols(f"b0:{R}")
    S = [[int(round(v)) for v in row] for row in (crn.nu_m - crn.nu_p)]
    NP = [[int(round(v)) for v in row] for row in crn.nu_p]; NM = [[int(round(v)) for v in row] for row in crn.nu_m]
    M = sp_.zeros(N, N); used = []
    for q in range(R):
        c = q // 2; l = ls[c % n]
        rev = mm and q % 2 == 0
        b = bs[q] if rev else 0
        if rev: used.append(bs[q])
        for i in range(N):
            if S[i][q]:
                for j in range(N):
                    if NP[j][q]: M[i, j] += (b + l) * S[i][q] * NP[j][q]
                    if NM[j][q] and rev: M[i, j] -= b * S[i][q] * NM[j][q]
    return conv, crn, sp, M, list(ls) + used
def run(n, mm=True):
    conv, crn, sp, M, gens0 = build(n, mm); N = len(sp); r = N - 3
    dom = sp_.ZZ[tuple(gens0)]
    Md = DomainMatrix.from_Matrix(M).convert_to(dom)
    xs = {s: sp_.Symbol(s.replace(":", "_")) for s in sp}
    for E in "EF": xs[E] = sp_.Symbol(f"u_{E}") + W * sum(xs[s] for s in sp if s.startswith(E + ":"))
    P = sp_.Integer(0); sg = (-1) ** r
    for T in itertools.combinations(range(N), 3):
        I = [i for i in range(N) if i not in T]
        d = Md.extract(I, I).charpoly()[-1] * (-1) ** len(I) if False else Md.extract(I, I).det()
        if d == dom.zero: continue
        P += sg * dom.to_sympy(d) * xs[sp[T[0]]] * xs[sp[T[1]]] * xs[sp[T[2]]]
    P = sp_.expand(P)
    gens = sorted(P.free_symbols - {W}, key=str); poly = sp_.Poly(P, *gens)
    neg = []; nmon = 0
    for mon, cf in poly.terms():
        nmon += 1; cw = sp_.Poly(cf, W)
        if any(c < 0 for c in cw.all_coeffs()):
            rr = [float(x) for x in cw.real_roots() if x > 0]
            neg.append((max(rr) if rr else 0, mon, sp_.factor(cf)))
    neg.sort(key=lambda t: -t[0])
    return nmon, neg, gens
if __name__ == "__main__":
    for n in range(2, int(sys.argv[1]) + 1):
        t0 = time.time(); nmon, neg, gens = run(n)
        roots = sorted({round(t[0], 6) for t in neg}, reverse=True)
        print(f"n={n} (MM): {nmon} monomials, {len(neg)} with a negative W-coefficient; distinct largest roots {roots[:6]} ({time.time()-t0:.0f}s)", flush=True)
        for rt, mon, cf in neg[:3]:
            print("    ", round(rt, 4), " ".join(f"{g}^{e}" if e > 1 else str(g) for g, e in zip(gens, mon) if e), ":", cf, flush=True)
