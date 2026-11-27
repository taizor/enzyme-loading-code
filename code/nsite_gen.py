import sys, time, sympy as sp_
from nsite_scan import gen
from nsite_trop import lead
for n in range(2, int(sys.argv[1]) + 1):
    t0 = time.time()
    for kb in [(1, 0), (0, 0)]:
        D, top = lead(n, *gen(n, (0,) * (2 * n), [kb] * n))
        print(f"n={n} kinase bits {kb}: {D}  (t^{top}) ({time.time()-t0:.0f}s)", flush=True)
