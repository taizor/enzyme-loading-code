"""Continuation of a wrong-sign branch: warm-started local CMA at decreasing loading bounds."""
import os, sys, numpy as np
NETF, start, lams = sys.argv[1], sys.argv[2], [float(v) for v in sys.argv[3:]]
sys.argv = ["sign_hunt.py", NETF, str(lams[0])]
exec(open("sign_hunt.py").read().split("dim = k + R")[0])
import cma
p = np.load(start)
for lam in lams:
    LOAD = lam; best = (np.inf, p)
    for sig, sd in ((0.3, 1), (1.0, 2), (0.1, 3)):
        es = cma.CMAEvolutionStrategy(best[1], sig, {"verbose": -9, "maxfevals": int(os.environ.get("BUD", "6000")), "seed": sd})
        es.optimize(val)
        if es.result.fbest < best[0]: best = (es.result.fbest, es.result.xbest)
    p = best[1]; v, f, b, x = verify(p)
    load = {E: round(sum(x[c] for c in cpl[E]) / x[ix[E]], 3) for E in enz}
    print(f"{NETF} lambda {lam:.3f}: calibrated min {best[0]:+.4f}; 50-digit sign {'-  WRONG' if v < 0 else '+'}; loadings {load}", flush=True)
    np.save(f"follow_{NETF}_{lam:.3f}.npy", p)
