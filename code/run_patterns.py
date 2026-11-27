"""Run gencert2 over a slice of the flux patterns of a network (skipping ones already done), appending to a log."""
import sys, os, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from gencert import MODULES
from gencert2 import terms_cached, patterns, cert_pattern
name, W, K, i0, i1 = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
done = {tuple(int(v) for v in s.split(",")) for s in sys.argv[6].split(";")} if len(sys.argv) > 6 else set()
conv = MODULES[name]; weights = {f"{E}:{S}": W for E, S, _ in conv}
terms, rank, species = terms_cached(conv, ())
pats = [p for p in patterns(conv) if p[0] not in done]
print(f"{name}: {len(pats)} remaining patterns; running {i0}..{i1 - 1}", flush=True)
for sigma, rays in pats[i0:i1]:
    t0 = time.time(); nm, nn, negs = cert_pattern(conv, sigma, rays, weights, terms, rank, species, K=K)
    print(f"   sigma {sigma}: {nm} monomials, {nn} wrong-signed ({time.time()-t0:.0f}s)", flush=True)
