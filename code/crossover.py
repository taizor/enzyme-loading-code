"""Crossover test: n_up = 5, n_down = 2.  Forward family (family_check) is wrong iff W < a = 13;
reversed family (rev_family) is wrong iff W < W_rev = 13.348.  At W = 13.2 only the reversed mechanism bites."""
import numpy as np
from family_check import family
from rev_family import rev_family
nu, nd = 5, 2
a = nd * (nu + 2) - 1; Wr = (3 * (nu - 1) + np.sqrt(9 * (nu - 1) ** 2 + 8 * (2 * nu - 1))) / 2
print(f"a = {a}, W_rev = {Wr:.5f}")
for W in (12.8, 13.2, 13.5):
    v, n = family(nu, nd, 1 / W, 40, dps=120)
    er, load, res = rev_family(nu, W, 40, nd=nd)
    print(f"W = {W} (loading bound 1/W = {1/W:.5f}):  forward family {'WRONG' if v < 0 else 'stable'} (value {v:+.5f}, formula {(1 - a / W) / (1 + a / W):+.5f});"
          f"  reversed family {'WRONG' if er < 0 else 'stable'} (loadings {', '.join(f'{k} {x:.4f}' for k, x in load.items())})", flush=True)
