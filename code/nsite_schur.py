"""Exact check of the n-site unsafe-side proof.  M = sum_r S[:,r] nu_+[:,r]^T (irreversible, unit flux), so that
J = M X^{-1}.  F = the 3n-1 fast species; a = E:S0, e = E.  Claims: sign det M[F,F] = (-1)^(3n-1),
s_a = M_aa - M_aF M_FF^-1 M_Fa = -1/n,  s_e = (n-1)/n."""
import sys, sympy as sp_
from famlaws import build_ext
for n in range(2, int(sys.argv[1]) + 1):
    conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
    crn, sp = build_ext(conv); N, R = crn.nu_p.shape
    S = sp_.Matrix(crn.nu_m - crn.nu_p).applyfunc(lambda v: sp_.Integer(int(round(v))))
    NP = sp_.Matrix(crn.nu_p).applyfunc(lambda v: sp_.Integer(int(round(v))))
    M = S * NP.T
    ix = {s: i for i, s in enumerate(sp)}
    slow = [ix["E:S0"], ix["E"], ix[f"F:S{n}"], ix["F"]]
    F = [i for i in range(N) if i not in slow]
    MFF = M.extract(F, F); d = MFF.det()
    out = []
    for j in (ix["E:S0"], ix["E"]):
        s = M[j, j] - (M.extract([j], F) * MFF.LUsolve(M.extract(F, [j])))[0, 0]
        out.append(sp_.nsimplify(s))
    print(f"n={n}: |F|={len(F)}, det M_FF = {d} (sign ok: {sp_.sign(d) == (-1) ** (3 * n - 1)}), s_a = {out[0]}, s_e = {out[1]}, W s_a + s_e = {sp_.factor(sp_.Symbol('W') * out[0] + out[1])}", flush=True)
