"""Discover mechanism forms for K-and-P sharing.  Monomials: distinct variables, no free enzymes, labels 1.  For each
formula, every REALIZABLE corner assignment (rules of kshare_unsafe.py; enumerated tier by tier) at numeric sample sizes:
the vertex value is a polynomial in W; record the largest real root (leading coefficient > 0).  Vectorized: a term is
active at a corner iff none of its position variables sits at 0, and then equals coef * prod n_t^e.
Usage: ksp_mech_discover.py formulas.pkl "n;n;..." [nproc]"""
import sys, re, pickle, itertools, time, numpy as np, flint
from multiprocessing import Pool
path = sys.argv[1]; d = pickle.load(open(path, "rb")); T, m = d["T"], d["m"]
SIZES = [tuple(int(x) for x in s.split(",")) for s in sys.argv[2].split(";")]
import os
ONEX = os.environ.get("ONEX")
F = [(i, mo, c) for i, (mo, c) in enumerate(d["formulas"]) if len(set(mo)) == len(mo) and all(v[0] != 'u' and v[-1] == 1 for v in mo) and 'W' in c
     and (not ONEX or sum(1 for v in mo if v[0] == 'X') == 1)]
HINT = [float(x) for x in os.environ.get("HINT", "").split(";")] if os.environ.get("HINT") else None
def kind_of(head): return "k" if head[0] == "k" else head.split("_")[0][:-1]
def tier_of(head): return int(head[1:]) if head[0] == "k" else int(head.split("_")[0][-1])
def corners(t): return [(0,), (1,)] if m[t] == 1 else [(0, 0), (1, 0), (0, 1)]     # 1 = at n_t
def tier_options(t, heads):
    cs = corners(t); out = set()
    for ch in itertools.product(cs, repeat=len(heads)):
        for st, en in itertools.permutations(range(len(cs)), 2):
            S, E = cs[st], cs[en]; used = set(); ok = True
            for h, c in zip(heads, ch):
                k = kind_of(h)
                if c == S: slot = (k, "start")
                elif c == E: slot = (k, "end")
                else: ok = False; break
                if k == "x" and slot[1] == "end" and t != T - 1: ok = False; break
                if k == "k" and slot[1] != "end": ok = False; break
                if slot in used: ok = False; break
                used.add(slot)
            if ok: out.add(ch); break
    return sorted(out)
def work(item):
    i, mo, c = item
    syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c))); iW = syms.index("W")
    ctx = flint.fmpz_mpoly_ctx.get(tuple(syms), "lex"); G = dict(zip(syms, ctx.gens())); p = eval(c, {}, G)
    dd = p.to_dict(); E = np.array([[int(x) for x in e] for e in dd.keys()], dtype=np.int64); C = np.array([float(int(v)) for v in dd.values()])
    heads = {}
    for k, s in enumerate(syms):
        if k == iW: continue
        head, j = s.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = k
    byt = {}
    for h in heads: byt.setdefault(tier_of(h), []).append(h)
    tiers = sorted(byt); opts = [tier_options(t, byt[t]) for t in tiers]
    # combos -> nonzero indicator per symbol
    combos = []
    for ch in itertools.product(*opts):
        nz = np.zeros(len(syms), bool); nz[iW] = True
        for t, cht in zip(tiers, ch):
            for h, pt in zip(byt[t], cht):
                for j, k in heads[h].items(): nz[k] = bool(pt[j])
        combos.append(nz)
    if not combos: return {}
    Z = np.array(combos)                                      # combos x syms
    used = E > 0                                              # terms x syms
    active = ~((~Z[:, None, :]) & used[None, :, :]).any(axis=2) if len(combos) * len(E) < 4e6 else None
    if active is None:
        active = np.array([~((~z[None, :]) & used).any(axis=1) for z in Z])
    degW = E[:, iW]; D = degW.max(); tierof = np.array([tier_of(s.rsplit("_", 1)[0]) if k != iW else -1 for k, s in enumerate(syms)])
    best = {}
    for size in SIZES:
        nv = np.array([float(size[t]) if t >= 0 else 1.0 for t in tierof])
        tv = C * np.prod(np.where(used & (np.arange(len(syms)) != iW)[None, :], nv[None, :] ** E, 1.0), axis=1)
        M = np.zeros((len(E), D + 1)); M[np.arange(len(E)), D - degW] = tv
        V = active.astype(float) @ M                          # combos x (D+1), highest degree first
        cand = range(len(V))
        if HINT is not None:
            w0 = HINT[SIZES.index(size)]; pw = w0 ** np.arange(D, -1, -1.0)
            cand = np.nonzero((V @ pw) < 0)[0]                # only polynomials negative at the hint can have a root above it
        for r_ in cand:
            co = V[r_]; nzc = np.nonzero(np.abs(co) > 1e-9 * max(1, np.abs(co).max()))[0]
            if len(nzc) == 0: continue
            co = co[nzc[0]:]
            if len(co) < 2 or co[0] <= 0: continue
            rr = [z.real for z in np.roots(co) if abs(z.imag) < 1e-7 * max(1, abs(z))]
            if rr and max(rr) > best.get(size, (-1e18,))[0]: best[size] = (max(rr), i, r_)
    return best
if __name__ == "__main__":
    NP = int(sys.argv[3]) if len(sys.argv) > 3 else 2; t0 = time.time(); top = {s: [] for s in SIZES}
    with Pool(NP) as pool:
        for k, b in enumerate(pool.imap_unordered(work, F, chunksize=10)):
            for s, v in b.items(): top[s].append(v)
            if k % 1000 == 0: print(f"   {k}/{len(F)} ({time.time()-t0:.0f}s)", flush=True)
    res = {}
    for s in SIZES:
        top[s].sort(reverse=True); res[s] = top[s][:10]
        print(f"{s}: best roots {[round(x[0], 6) for x in top[s][:4]]}  formulas {[x[1] for x in top[s][:4]]}", flush=True)
    pickle.dump(res, open(path.replace(".pkl", "_mechdisc.pkl"), "wb"))
