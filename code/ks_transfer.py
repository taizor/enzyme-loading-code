"""Six-state transfer for a kinase on an arbitrary set S of tiers (ring coordinates of ks_ring_gen).
Cut after tier t shares laws {U_t, K} and rows {P_t, zK}.  State = (kL, uL, zl, pl): whether the left side covers
K, U_t (laws) and zK, P_t (rows); kL + uL = zl + pl.  Tier t (with its free parts u_F, u_T_t, and u_K, u_E on tier 0)
covers F_t (f_t), U_t iff uL_out (P_t iff pl_out), U_{t-1} iff not uL_in (P_{t-1} iff not pl_in), K iff kL_out and not
kL_in (zK likewise), E (zE) on tier 0.  Coordinates sorted in the PAR-aligned global orders
   laws: E, F_0, U_0, ..., F_L, U_L, K      rows: zE, f_0, P_0, ..., f_L, Q, zK.
coefficient = sum over state paths of prod_t (-1)^(kL_in*(#laws_t - [K]) + zl_in*(#rows_t - [zK])) * M_t.
Usage: ks_transfer.py formulas.pkl [stride]"""
import sys, pickle, re, random, itertools, collections
from ks_ring_gen import setup, colsum
STATES = [(0, 0, 0, 0), (1, 1, 1, 1), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1)]
def orders(G):
    T, L = G["T"], G["L"]; e = G["kin"][0][0] == "E"
    lo = (["E"] if e else []) + sum([[f"F{t}", f"U{t}"] for t in range(T)], []) + ["K"]
    ro = (["zE"] if e else []) + sum([[f"f{t}", f"P{t}" if t < L else "Q"] for t in range(T)], []) + ["zK"]
    return lo, ro
def tier_coords(G, t, si, so):
    L = G["L"]; lw, rw = [f"F{t}"], [f"f{t}"]
    if so[1]: lw.append(f"U{t}")
    if so[3]: rw.append(f"P{t}" if t < L else "Q")
    if t > 0 and not si[1]: lw.append(f"U{t-1}")
    if t > 0 and not si[3]: rw.append(f"P{t-1}")
    if so[0] and not si[0]: lw.append("K")
    if so[2] and not si[2]: rw.append("zK")
    if t == 0 and G["kin"][0][0] == "E": lw.append("E"); rw.append("zE")
    return lw, rw
def tiers_of(pat, T):
    B = collections.defaultdict(list)
    for v in pat:
        if v[0] == "u":
            e = v[1]
            t = 0 if e in ("K", "E") else int(e[1:])
        else: t = v[1]
        B[t].append(v)
    return [B[t] for t in range(T)]
def transfer(G, pat, val, Wv):
    T, L = G["T"], G["L"]; lo, ro = orders(G); tv = tiers_of(pat, T)
    init = (0, 1, 0, 1); final = (1, 1, 1, 1)
    vec = {init: 1.0}
    for t in range(T):
        nxt = collections.defaultdict(float)
        outs = [final] if t == L else STATES
        for si, x in vec.items():
            if x == 0: continue
            for so in outs:
                if si[0] and not so[0] or si[2] and not so[2]: continue      # K stays covered once covered
                lw, rw = tier_coords(G, t, si, so)
                if len(lw) != len(tv[t]) or len(rw) != len(tv[t]): continue
                if any(c not in lo for c in lw): continue
                lw = sorted(lw, key=lo.index); rw = sorted(rw, key=ro.index)
                m = colsum(G, tv[t], val, Wv, lw, rw) if tv[t] else 1.0
                if m == 0: continue
                sg = (-1) ** (si[0] * (len(lw) - ("K" in lw)) + si[2] * (len(rw) - ("zK" in rw)))
                nxt[so] += x * sg * m
        vec = nxt
    return vec.get(final, 0.0)
if __name__ == "__main__":
    d = pickle.load(open(sys.argv[1], "rb")); G = setup(d); F = d["formulas"]; stride = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    random.seed(4); bad = 0; n = 0
    for i, (pat, f) in enumerate(F):
        if i % stride: continue
        vals = {}
        def val(s):
            if s not in vals: vals[s] = random.uniform(-2, 2)
            return vals[s]
        Wv = 1.33; vals["W"] = Wv
        for s in set(re.findall(r"[A-Za-z]\w*", f)): val(s)
        fv = eval(f, {}, dict(vals)); c = transfer(G, pat, val, Wv); n += 1
        if abs(c - fv) > 1e-7 * max(1, abs(fv)):
            bad += 1
            if bad <= 3: print("MISMATCH", pat, c, fv)
    print(f"{sys.argv[1]}: {n} formulas, transfer mismatches {bad}")
