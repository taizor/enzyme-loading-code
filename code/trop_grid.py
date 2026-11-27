import sys, time, sympy as sp_
from face_gen import directions
from tropdet import lead_term, W
grid = [tuple(int(v) for v in t.split(",")) for t in sys.argv[1].split(";")]
for nu, nd in grid:
    for kind in ("fwd", "rev"):
        t0 = time.time(); conv, sigma, wx, wrate = directions(nu, nd, kind)
        D, top, detLP, r = lead_term(conv, sigma, wx, wrate)
        stab = sp_.factor((-1) ** r * D / detLP)
        a = nd * (nu + 2) - 1; c = W ** 2 - 3 * (nu - 1) * W - 2 * (2 * nu - 1)
        pred = (W - a) if kind == "fwd" else c
        q = sp_.cancel(stab / pred)
        ok = q.is_number and q > 0
        print(f"({nu},{nd}) {kind}: lead t^{top/100:+.2f}  {stab}   /prediction = {q}  {'MATCH' if ok else 'MISMATCH'}  ({time.time()-t0:.0f}s)", flush=True)
