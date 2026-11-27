"""Unsafe side for the 3-tier single-phosphatase cascade: Newton test just below W_c at the two vertex combinations
  mixed  = tier0 (1,0,-1)^n0, tier1 (-1,0,-2)^n1, tier2 (1,1,-1)^n2   (F1, F2, F3)
  fwd    = tier0 (1,0,-1)^n0, tier1 (1,0,-1)^n1, tier2 (1,0,0)^n2     (F4)"""
import sys, sympy as sp
from casc_newton import unsafe_at
def Fs(n0, n1, n2):
    return dict(F1=(n2 + 1) * ((n0 + 1) * (n1 + 1) - 2), F2=(n2 + 1) * (n1 * (n0 + 2) - 1),
                F3=n2 * ((n0 + 2) * (n1 + 1) - 2) - 1, F4=n2 * ((n0 + 2) * n1 + 2) - 1)
for spec in sys.argv[1:]:
    ns = [int(v) for v in spec.split(",")]; F = Fs(*ns); Wc = max(F.values())
    combos = {"mixed": [(1, 0, -1)] * ns[0] + [(-1, 0, -2)] * ns[1] + [(1, 1, -1)] * ns[2],
              "fwd": [(1, 0, -1)] * ns[0] + [(1, 0, -1)] * ns[1] + [(1, 0, 0)] * ns[2]}
    out = []
    for name, cb in combos.items():
        for Wv in (Wc * (1 - 1e-4), Wc * (1 + 1e-4)):
            nsup, nneg, best = unsafe_at("casc_T3_PPP.pkl", ns, cb, Wv)
            out.append(f"{name} W={Wv:.4f}: neg {nneg}, vertex {'%s coef %.3g margin %.3f' % (best[0], best[1], best[2]) if best else 'none'}")
    print(f"{ns}: F = {F}, W_c = {Wc}")
    for o in out: print("   ", o)
