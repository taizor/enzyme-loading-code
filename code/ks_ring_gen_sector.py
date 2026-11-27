"""Check of the general ring formula for S = {a, b}: for tight-ring patterns,
   coefficient = prod_{outside blocks} M_b(parallel) * [A + D + sigma (B + C)],  sigma = (-1)^(T'+1), T' = b - a + 1,
with ring-tier minors in the canonical sector orders (end tiers with or without their outside interface).
Usage: ks_ring_gen_sector.py formulas.pkl"""
import sys, pickle, re, random, collections
from ks_ring_gen import setup, colsum, block_sum, blocks_of, PARMAP
d = pickle.load(open(sys.argv[1], "rb")); G = setup(d); T, L = G["T"], G["L"]; F = d["formulas"]
S = [t for t in range(T) if "K" in d["kin"][t]]; a, b = min(S), max(S); Tp = b - a + 1; sig = 1 if Tp % 2 else -1
par = PARMAP(G); random.seed(2)
def ring_coords(t, s, r, size):
    U, Fc, P, f = f"U{t}", f"F{t}", (f"P{t}" if t < L else "Q"), f"f{t}"
    Up = "K" if t == 0 else f"U{t-1}"; Pp = "zK" if t == 0 else f"P{t-1}"
    if t == a and t == 0:                     # first tier, kinase K only
        lw = {"U": [U, Fc], "K": ["K", Fc]}[s]; rw = {"p": [P, f], "m": ["zK", f]}[r]; return lw, rw
    if t == a:                                 # 2D first tier, maybe with the outside interface (U_{a-1}, P_{a-1})
        up = size == 3
        lw = ([Up] if up else []) + {"U": [U, Fc], "K": ["K", Fc]}[s]; rw = ([Pp] if up else []) + {"p": [P, f], "m": ["zK", f]}[r]
        return lw, rw
    if t == b:                                 # last ring tier; covers (U_b, P_b) or not
        dn = (size == 3)
        lw = {"U": ["K"], "K": [Up]}[s] + ([U] if dn else []) + [Fc]; rw = {"p": ["zK"], "m": [Pp]}[r] + ([P] if dn else []) + [f]
        return lw, rw
    return {"U": [U, Fc], "K": [Up, Fc]}[s], {"p": [P, f], "m": [Pp, f]}[r]
n_t = n_ok = n_bad = 0
import os
STRIDE = int(os.environ.get('STRIDE', '1'))
for ii, (pat, fstr) in enumerate(F):
    if ii % STRIDE: continue
    vals = {}
    def val(s):
        if s not in vals: vals[s] = random.uniform(-2, 2)
        return vals[s]
    Wv = 1.29; vals["W"] = Wv
    for s_ in set(re.findall(r"[A-Za-z]\w*", fstr)): val(s_)
    tot, terms = block_sum(G, pat, val, Wv)
    if len(terms) < 2: continue
    n_t += 1; fv = eval(fstr, {}, dict(vals))
    blocks = blocks_of(pat); paral = [t_ for t_ in terms if t_[0]][0]; la = paral[1]
    O = 1.0; ring = {}
    for bi, (bk, vb) in enumerate(blocks):
        if bk[0] == "tier" and a <= bk[1] <= b: ring[bk[1]] = vb; continue
        lc = sorted(la[bi], key=G["laws"].index); O *= colsum(G, vb, val, Wv, lc, [par[c] for c in lc])
    val_ = 0.0
    for s in "UK":
        for r in "pm":
            prod = 1.0
            for t in range(a, b + 1):
                lw, rw = ring_coords(t, s, r, len(ring[t])); prod *= colsum(G, ring[t], val, Wv, lw, rw)
            val_ += (sig if (s + r) in ("Um", "Kp") else 1) * prod
    if abs(O * val_ - fv) < 1e-7 * max(1, abs(fv)): n_ok += 1
    else: n_bad += 1
print(f"{sys.argv[1]}: S = {S}, T' = {Tp}: {n_t} multi-term (tight ring) patterns, formula OK {n_ok}, mismatches {n_bad}")
