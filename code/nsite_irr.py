"""Irreversible limit of the n-site cycle, all sites cycling forward with flux l_i at site i:
J = M_l X^{-1},  M_l = sum_r l_site(r) S_r nu_+r^T,   (-1)^r e_r(J) prod x = (-1)^r sum_{|T|=3} det M_l[~T,~T] prod_{j in T} x_j,
with x_E = u_E + W * sum E-complexes, x_F = u_F + W * sum F-complexes.  Collect coefficients (polynomials in W)."""
import sys, time, itertools, sympy as sp_
from collections import defaultdict
from sympy.polys.matrices import DomainMatrix
from famlaws import build_ext
W = sp_.Symbol("W")
def run(n):
    conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
    crn, sp = build_ext(conv); N, R = crn.nu_p.shape; r = N - 3
    ls = sp_.symbols(f"l0:{n}")
    S = [[int(round(v)) for v in row] for row in (crn.nu_m - crn.nu_p)]
    NP = [[int(round(v)) for v in row] for row in crn.nu_p]
    M = sp_.zeros(N, N)
    for q in range(R):
        c = q // 2; l = ls[c % n]
        for i in range(N):
            if S[i][q]:
                for j in range(N):
                    if NP[j][q]: M[i, j] += l * S[i][q] * NP[j][q]
    dom = sp_.ZZ[ls]
    Md = DomainMatrix.from_Matrix(M).convert_to(dom)
    xs = {s: sp_.Symbol(s.replace(":", "_")) for s in sp}
    for E in "EF":
        xs[E] = sp_.Symbol(f"u_{E}") + W * sum(xs[s] for s in sp if s.startswith(E + ":"))
    tot = defaultdict(lambda: sp_.Integer(0)); sg = (-1) ** r
    for T in itertools.combinations(range(N), 3):
        I = [i for i in range(N) if i not in T]
        d = Md.extract(I, I).det()
        if d == dom.zero: continue
        tot_T = sp_.expand(sg * dom.to_sympy(d) * xs[sp[T[0]]] * xs[sp[T[1]]] * xs[sp[T[2]]])
        tot[T] = tot_T
    P = sp_.expand(sum(tot.values()))
    gens = sorted(P.free_symbols - {W}, key=str)
    poly = sp_.Poly(P, *gens)
    neg = []; nmon = 0
    for mon, cf in poly.terms():
        nmon += 1
        cw = sp_.Poly(cf, W)
        if any(c < 0 for c in cw.all_coeffs()):
            rr = [float(x) for x in cw.real_roots() if x > 0]
            neg.append((max(rr) if rr else 0, mon, sp_.factor(cf)))
    neg.sort(key=lambda t: -t[0])
    return nmon, neg, gens
if __name__ == "__main__":
    for n in range(2, int(sys.argv[1]) + 1):
        t0 = time.time(); nmon, neg, gens = run(n)
        print(f"n={n}: {nmon} monomials, {len(neg)} with a negative W-coefficient; largest positive root {neg[0][0] if neg else None} ({time.time()-t0:.0f}s)", flush=True)
        for rt, mon, cf in neg[:4]:
            print("    ", round(rt, 4), " ".join(f"{g}^{e}" if e > 1 else str(g) for g, e in zip(gens, mon) if e), ":", cf, flush=True)
