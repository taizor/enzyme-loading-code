"""Sub-path monotonicity of the forms of Conjecture 64 (symbolic, per T).  For the path n_0..n_L and the sub-path without
its last (first) tier, form i of the sub-path is compared with form i (i + 1) of the full path:
  D_beta = beta_full - beta_sub >= 0  and  2 D_beta - (delta_full - delta_sub) >= 0
as polynomials in a_t = n_t - 1 >= 0 with all coefficients >= 0.  Then Q_full(W) - Q_sub(W) = -D_beta (W+2) + D_delta
<= -D_beta W <= 0 for W >= 0, so each sub-path root is at most a full-path root.  Usage: ksp_mono_sym.py Tmin Tmax"""
import sys, sympy as sp
from ksp_rule import all_forms
def nonneg(p, A):
    P = sp.Poly(sp.expand(p), *A)
    return all(c >= 0 for c in P.coeffs())
for T in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    A = sp.symbols(f"a0:{T}"); N = [1 + a for a in A]
    full = all_forms(N); bad = 0; tot = 0
    for name, sub, shift, Asub in (("drop last", N[:-1], 0, A), ("drop first", N[1:], 1, A)):
        if len(sub) < 3: continue
        for i, (bs, ds) in enumerate(all_forms(sub)):
            bf, df = full[min(i + shift, len(full) - 1)]
            Db = bf - bs; Dd = df - ds; tot += 1
            if not (nonneg(Db, A) and nonneg(2 * Db - Dd, A)): bad += 1; print("  fails:", name, i)
    print(f"T = {T}: {tot} comparisons, failures {bad}", flush=True)
