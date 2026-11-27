export PYTHONHASHSEED=0
ONLY="-1,1,1,1,1,-1,1,1;-1,1,1,1,1,-1,-1,-1;-1,1,-1,-1,1,-1,1,1;-1,1,-1,-1,1,-1,-1,-1;-1,-1,1,1,-1,-1,1,1;-1,-1,1,1,-1,-1,-1,-1;-1,-1,-1,-1,-1,-1,1,1;-1,-1,-1,-1,-1,-1,-1,-1" python3 cert_quad_clamped.py sharedP31 "E1" 3 1 19 1 32
python3 - <<'PY'
import os, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from face_gen import motif
from gencert2 import terms_cached, patterns
from gencert3 import cert_pattern_exact
conv = motif(1, 3)[0]
terms, rank, species = terms_cached(conv, ("E1",)); pats = patterns(conv)
print(f"motif (1,3) clamped E1: W = 8, {len(terms)} core terms, {len(pats)} patterns", flush=True)
for sigma, rays in pats:
    t0 = time.time(); nm, nn, negs, mx = cert_pattern_exact(conv, sigma, rays, 8, 1, terms, rank, species, K=24)
    print(f"   sigma {sigma}: {nm} monomials, {nn} wrong-signed, max |coef| {mx} ({time.time()-t0:.0f}s)", flush=True)
PY
