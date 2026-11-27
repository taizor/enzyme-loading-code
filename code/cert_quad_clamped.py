"""Quadratic-irrational exact certificate W = (alpha + beta sqrt d)/q with clamped species.
Usage: python3 cert_quad_clamped.py NAME "clamped" alpha beta d q K [ONLY env]"""
import os, sys, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from gencert import MODULES
from gencert2 import terms_cached, patterns
from gencert4 import cert_pattern_quad
name, cl = sys.argv[1], tuple(s for s in sys.argv[2].split(",") if s)
alpha, beta, d, q, K = (int(v) for v in sys.argv[3:8])
conv = MODULES[name]; terms, rank, species = terms_cached(conv, cl); pats = patterns(conv)
if os.environ.get("ONLY"):
    want = [tuple(int(v) for v in t.split(",")) for t in os.environ["ONLY"].split(";")]; pats = [p for p in pats if p[0] in want]
print(f"{name} clamped {cl}: W = ({alpha} + {beta} sqrt {d})/{q}; {len(pats)} patterns", flush=True)
for sigma, rays in pats:
    t0 = time.time(); nm, nn, nz, negs = cert_pattern_quad(conv, sigma, rays, alpha, beta, d, q, terms, rank, species, K=K)
    print(f"   sigma {sigma}: {nm} nonzero, {nn} wrong-signed, {nz} exactly zero ({time.time()-t0:.0f}s)", flush=True)
