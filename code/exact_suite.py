"""Exact-integer rerun of the module certificates behind Theorem 3 (composition) and Proposition 4 (off-path sharing).
Each entry: (label, conversions, clamped species, p, q).  Uniform weight W = p/q on every complex of every
non-clamped enzyme; clamped species are chemostatted (removed).  Logs one line per flux pattern.
Usage: python3 exact_suite.py [label ...]   (default: all, in order)"""
import os, sys, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from gencert import MODULES
from gencert2 import terms_cached, patterns
from gencert3 import cert_pattern_exact

PAR = [("E1", "A", "Ap"), ("P", "Ap", "A"), ("E2", "C", "Cp"), ("P", "Cp", "C")]
SIB = [("E1", "A", "Ap"), ("E2", "Ap", "A"), ("Ap", "C", "Cp"), ("P", "Cp", "C"), ("Ap", "D", "Dp"), ("P", "Dp", "D")]
SUITE = [
    ("1site/standalone", MODULES["1site"], (), 1, 1), ("1site/clamped", MODULES["1site"], ("E",), 1, 1),
    ("2site/standalone", MODULES["2site"], (), 1, 1), ("2site/clamped", MODULES["2site"], ("E",), 1, 1),
    ("3site/standalone", MODULES["3site"], (), 2, 1), ("3site/clamped", MODULES["3site"], ("E",), 2, 1),
    ("conv1/none", MODULES["conv1"], (), 1, 1), ("conv1/Ka", MODULES["conv1"], ("Ka",), 1, 1),
    ("conv1/Kb", MODULES["conv1"], ("Kb",), 1, 1), ("conv1/KaKb", MODULES["conv1"], ("Ka", "Kb"), 1, 1),
    ("prime/none", MODULES["prime"], (), 1, 1), ("prime/Ka", MODULES["prime"], ("Ka",), 1, 1),
    ("prime/Kb", MODULES["prime"], ("Kb",), 1, 1), ("prime/KaKb", MODULES["prime"], ("Ka", "Kb"), 1, 1),
    ("parallelP", PAR, (), 1, 1),
    ("sibP", SIB, (), 1, 1),
    ("convdual/KaKb", MODULES["convdual"], ("Ka", "Kb"), 1, 1), ("convdual/Ka", MODULES["convdual"], ("Ka",), 1, 1),
    ("convdual/none", MODULES["convdual"], (), 1, 1),
]
want = set(sys.argv[1:])
K = int(os.environ.get("SHARDS", "16"))
for label, conv, clamped, p, q in SUITE:
    if want and label not in want: continue
    t0 = time.time(); terms, rank, species = terms_cached(conv, clamped)
    pats = patterns(conv); tot = 0; bad = 0; mx = 0
    print(f"{label}: W = {p}/{q}, {len(terms)} core terms, rank {rank}, {len(pats)} patterns ({time.time()-t0:.0f}s)", flush=True)
    for sigma, rays in pats:
        t1 = time.time(); nm, nn, negs, m = cert_pattern_exact(conv, sigma, rays, p, q, terms, rank, species, K=K if len(terms) > 20000 else 1)
        tot += nm; bad += nn; mx = max(mx, m)
        print(f"   sigma {sigma}: {nm} monomials, {nn} wrong-signed, max |coef| {m} ({time.time()-t1:.0f}s)", flush=True)
    print(f"== {label}: {'CERTIFIED' if bad == 0 else 'FAILED'} ({bad} wrong-signed of {tot}; max |coef| {mx})", flush=True)
