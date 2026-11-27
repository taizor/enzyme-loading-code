"""Which flux-direction patterns carry wrong-signed coefficients at uniform loading <= 1/W?"""
import sys, time
from gencert import cert, MODULES
name = sys.argv[1]
for W in [float(v) for v in sys.argv[2:]]:
    conv = MODULES[name]; weights = {f"{E}:{S}": W for E, S, _ in conv}
    bad_pats = []
    def hook(sigma, poly, rank):
        sg = (-1) ** rank; nb = sum(1 for v in poly.values() if sg * v < 0)
        bad_pats.append((tuple(int(v) for v in sigma), nb)); return nb
    t0 = time.time(); bad, npat, nm, nt = cert(conv, (), weights, hook=hook)
    print(f"{name} W={W:g}: {npat} patterns, wrong-signed in {len(bad_pats)}: {bad_pats}  ({time.time()-t0:.0f}s)", flush=True)
    print("   conversions:", conv, flush=True)
