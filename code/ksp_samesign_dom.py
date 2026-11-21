"""Domination inequalities that close the envelope of the same-sign automaton (ksp_samesign.py), as polynomials in
a_t = n_t - 1 (python-flint), at the two ends s = m/M = 0 and s = 1 (all path values are linear in s, so the two ends
suffice for s in [0, 1]):
 (D1) K_t(S^(j)_{t-1}) <= beta_t        for 2 <= j <= t-1   (beta to j-1, k@j, f..f, K@t)
 (D2) K_t(s_{t-1})     <= beta_t        (start small, f..f, K@t)
 (D3) k_t(B^(j)_{t-1}) <= S^(1)_t       for 2 <= j <= t-1   (k@1, f..f, K@j, F..F, k@t  versus  k@1, f..f)
Reports, for each t, whether every difference has nonnegative coefficients.   Usage: ksp_samesign_dom.py Tmax"""
import sys, flint
def offs(n, tt, op, s):
    ev = tt % 2 == 0
    if s == 0: o = {"F": 0 if ev else n, "f": n if ev else 0, "k": 0 if ev else n + 1, "K": n + 1 if ev else 0}
    else: o = {"F": -n if ev else n, "f": n if ev else -n, "k": -n if ev else n + 1, "K": n + 1 if ev else -n}
    sl = {"F": n + 1, "f": n + 1, "k": n, "K": n}
    return sl[op], o[op]
def run(n, start, ops, s):
    v = start
    for tt, op in enumerate(ops, 1):
        sl, o = offs(n[tt], tt, op, s); v = sl * v + o
    return v
if __name__ == "__main__":
    for t in range(2, int(sys.argv[1]) + 1):
        ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{i}" for i in range(t + 1)), "lex"); A = ctx.gens(); n = [1 + a for a in A]
        res = {"D1": True, "D2": True, "D3": True}
        for s in (0, 1):
            b0 = (n[0] + 1) if s == 0 else 1 + 0 * n[0]; s0 = n[0] if s == 0 else 0 * n[0]
            beta = run(n, b0, "F" * t, s); S1 = run(n, b0, "k" + "f" * (t - 1), s)
            for j in range(2, t):
                d1 = beta - run(n, b0, "F" * (j - 1) + "k" + "f" * (t - 1 - j) + "K", s)
                d3 = S1 - run(n, b0, "k" + "f" * (j - 2) + "K" + "F" * (t - 1 - j) + "k", s)
                res["D1"] &= d1.is_zero() or all(c >= 0 for c in d1.coeffs())
                res["D3"] &= d3.is_zero() or all(c >= 0 for c in d3.coeffs())
            d2 = beta - run(n, s0, "f" * (t - 1) + "K", s)
            res["D2"] &= d2.is_zero() or all(c >= 0 for c in d2.coeffs())
        print(f"t = {t}: coefficientwise nonnegative at s = 0 and s = 1: {res}", flush=True)
