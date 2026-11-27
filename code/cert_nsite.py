"""Exact certificate for the n-site distributive cycle (kinase E, phosphatase F, forms S0..Sn), W = p/q, optional clamp.
Usage: python3 cert_nsite.py n p q K i0 i1 [clamped]"""
import os, sys, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from gencert2 import terms_cached, patterns
from gencert3 import cert_pattern_exact
n, p, q, K, i0, i1 = (int(v) for v in sys.argv[1:7]); cl = tuple(s for s in (sys.argv[7] if len(sys.argv) > 7 else "").split(",") if s)
conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
t0 = time.time(); terms, rank, species = terms_cached(conv, cl); pats = patterns(conv)
print(f"{n}-site{' clamped ' + str(cl) if cl else ''}: W = {p}/{q}, {len(terms)} core terms, rank {rank}, {len(pats)} patterns ({time.time()-t0:.0f}s); running {i0}..{i1-1}", flush=True)
for sigma, rays in pats[i0:i1]:
    t1 = time.time(); nm, nn, negs, mx = cert_pattern_exact(conv, sigma, rays, p, q, terms, rank, species, K=K)
    print(f"   sigma {sigma}: {nm} monomials, {nn} wrong-signed, max |coef| {mx} ({time.time()-t1:.0f}s)", flush=True)
