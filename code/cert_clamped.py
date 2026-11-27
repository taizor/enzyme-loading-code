"""Exact certificate of a MODULES network with some species clamped (chemostatted), uniform W = p/q.
Usage: python3 cert_clamped.py NAME "clamped,list" p q K i0 i1"""
import os, sys, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from gencert import MODULES
from gencert2 import terms_cached, patterns
from gencert3 import cert_pattern_exact
name, cl, p, q, K, i0, i1 = sys.argv[1], tuple(s for s in sys.argv[2].split(",") if s), *(int(v) for v in sys.argv[3:8])
conv = MODULES[name]; t0 = time.time(); terms, rank, species = terms_cached(conv, cl); pats = patterns(conv)
print(f"{name} clamped {cl}: W = {p}/{q}, {len(terms)} core terms, rank {rank}, {len(pats)} patterns ({time.time()-t0:.0f}s); running {i0}..{i1-1}", flush=True)
for sigma, rays in pats[i0:i1]:
    t1 = time.time(); nm, nn, negs, mx = cert_pattern_exact(conv, sigma, rays, p, q, terms, rank, species, K=K)
    print(f"   sigma {sigma}: {nm} monomials, {nn} wrong-signed, max |coef| {mx} ({time.time()-t1:.0f}s)", flush=True)
