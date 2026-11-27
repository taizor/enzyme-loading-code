"""Position certificate at the conjectured threshold W_c = max(a, W_rev) over ALL 9^(nu+nd) rung-vertex combos
(every flux pattern at once): min coefficient at W_c (should be >= 0) and at W_c(1 - 1e-6) (should be < 0)."""
import sys, time, itertools, numpy as np, sympy as sp_
from motif_vertex2 import load, FWD, BWD
nu, nd = int(sys.argv[1]), int(sys.argv[2]); t0 = time.time()
a = nd * (nu + 2) - 1; Wr = max(sp_.Poly(sp_.Symbol("W") ** 2 - 3 * (nu - 1) * sp_.Symbol("W") - 2 * (2 * nu - 1)).real_roots())
Wc = max(a, float(Wr))
conc, terms, allv, uniq, F, bad = load(nu, nd)
print(f"({nu},{nd}): a = {a}, W_rev = {float(Wr):.6f}, W_c = {Wc:.6f}; {len(uniq)} distinct coefficients, non-multi-affine {bad} ({time.time()-t0:.0f}s)", flush=True)
VX = sorted(set(FWD) | set(BWD)); n = nu + nd
mins = {}
for Wv in (Wc * (1 - 1e-6), Wc, Wc * (1 + 1e-6), 1.5 * Wc, 3 * Wc):
    m = np.inf
    combos = itertools.product(VX, repeat=n)
    while True:
        chunk = list(itertools.islice(combos, 200000))
        if not chunk: break
        V = np.array([[v for vert in c for v in vert] for c in chunk], float)
        out = F(Wv, *V.T)
        m = min(m, min(np.min(np.broadcast_to(np.asarray(o, float), (V.shape[0],))) for o in out))
    mins[Wv] = m
    print(f"   W = {Wv:.6f}: min coefficient over all vertex combos = {m:+.3e}  ({time.time()-t0:.0f}s)", flush=True)
ok = mins[Wc] > -1e-9 and mins[Wc * (1 - 1e-6)] < 0 and mins[1.5 * Wc] >= 0 and mins[3 * Wc] >= 0
print(f"== ({nu},{nd}) position certificate threshold = max(a, W_rev): {ok}", flush=True)
