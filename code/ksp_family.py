"""Mechanism FAMILY for K and P on every tier, any T, without the universal formulas.  Candidate target: a base species
per tier (exactly one X, the others C0 or FC), plus one extra C1 on a tier k >= 1 and one extra FC on a tier f whose base
is not FC (T + 2 species).  Coefficient: kshare_univ.symbolic of the single monomial; vertex values at every realizable
corner (ksp_mech_discover rules); polynomials in (n, W) with positive leading coefficient in W are kept.  For sample sizes
the largest root over the family is recorded with its form.  Usage: KS_PH=P,..,P ksp_family.py T nsamples [nproc]"""
import sys, re, itertools, random, pickle, time, numpy as np, flint, sympy as sp
sys.setrecursionlimit(200000)
from multiprocessing import Pool
import kshare_univ as U
T = int(sys.argv[1]); NS = int(sys.argv[2]); NP = int(sys.argv[3]) if len(sys.argv) > 3 else 2
import os
random.seed(3); SIZES = [tuple([1] * T)] + [tuple(2 if u == v else 1 for u in range(T)) for v in range(T)]
SIZES += [tuple(random.choice([1, 1, 2, 3, 5, 10, 40, 200]) for _ in range(T)) for _ in range(NS)]
if os.environ.get("EXTRA"): SIZES += [tuple(int(x) for x in z.split(",")) for z in os.environ["EXTRA"].split(";")]
LOGS = np.log(np.array(SIZES, float))
Sx = U.setup(T, set(range(T))); m = Sx["m"]
def kind_of(head): return "k" if head[0] == "k" else head.split("_")[0][:-1]
def tier_of(head): return int(head[1:]) if head[0] == "k" else int(head.split("_")[0][-1])
def corners(t): return [(0,), (1,)] if m[t] == 1 else [(0, 0), (1, 0), (0, 1)]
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
def species(kind, t):
    return {"X": ("X", t, 1), "C0": ("C", t, 0, 1), "C1": ("C", t, 1, 1), "FC": ("FC", t, 1)}[kind]
def candidates():
    for i in ([int(x) for x in os.environ['ONLYI'].split(',')] if os.environ.get('ONLYI') else range(T)):
        bases = itertools.product(("C0", "FC"), repeat=T - 1)
        if os.environ.get("RESTRICT"):   # base FC only on a prefix of tiers (observed: none, {0}, {0,1})
            bases = [tuple(("FC" if t < q else "C0") for t in range(T - 1)) for q in range(int(os.environ["RESTRICT"]) + 1)]
        for base in bases:
            b = list(base[:i]) + ["X"] + list(base[i:])
            last = int(os.environ.get("LASTK", "0"))
            krange = range(max(1, T - last), T) if last else range(1, T)
            for k in krange:
                for f in (range(T - last, T) if last else range(T)):
                    if b[f] == "FC": continue
                    mono = [species(b[t], t) for t in range(T)] + [species("C1", k), species("FC", f)]
                    yield (i, tuple(b), k, f), tuple(sorted(mono, key=str))
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); G = ctx.gens()
def parse_poly(c, syms):
    """Expanded polynomial string -> {exponent tuple: int}, split at top-level + / - (no deep eval)."""
    idx = {s: k for k, s in enumerate(syms)}; out = {}
    toks = re.split(r"(?<=[\w)])\s*([+-])\s*", c.strip())
    sign = 1; terms = []
    if toks and toks[0] == "": toks = toks[1:]
    cur = toks[0]; rest = toks[1:]
    terms.append((1, cur))
    for k in range(0, len(rest), 2): terms.append((1 if rest[k] == "+" else -1, rest[k + 1]))
    for sg, t in terms:
        t = t.strip()
        if t.startswith("-"): sg = -sg; t = t[1:].strip()
        coef = 1; ex = [0] * len(syms)
        for f in t.split("*") if "**" not in t else re.split(r"\*(?!\*)(?<!\*\*)", t):
            pass
        for f in re.findall(r"[A-Za-z]\w*(?:\^\d+|\*\*\d+)?|\d+", t):
            if f[0].isdigit(): coef *= int(f)
            else:
                mm = re.match(r"([A-Za-z]\w*)(?:\^(\d+)|\*\*(\d+))?", f); e_ = int(mm.group(2) or mm.group(3) or 1)
                ex[idx[mm.group(1)]] += e_
        key = tuple(ex); out[key] = out.get(key, 0) + sg * coef
    return {k: v for k, v in out.items() if v}
def urows(A):
    A = np.ascontiguousarray(A); v = A.view(np.dtype((np.void, A.dtype.itemsize * A.shape[1]))).ravel()
    _, idx = np.unique(v, return_index=True); return A[idx]
def work(item):
    key, mono = item
    if not U.matchable(Sx, mono): return key, []
    c = str(U.symbolic(Sx, mono, U.Rows(Sx)))
    if c == "0" or "W" not in c: return key, []
    syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c)) - {"W"}) + ["W"]; nS = len(syms) - 1
    dd = parse_poly(c, syms); Ex = np.array([[int(x) for x in e] for e in dd.keys()], dtype=np.int64); Co = [int(v) for v in dd.values()]
    heads = {}; tier_sym = []
    for k, s_ in enumerate(syms[:-1]):
        head, j = s_.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = k; tier_sym.append(tier_of(head))
    tier_sym = np.array(tier_sym)
    agg = np.zeros((len(Ex), T + 1), dtype=np.int64)
    for t in range(T): agg[:, t] = Ex[:, :nS][:, tier_sym == t].sum(axis=1)
    agg[:, T] = Ex[:, nS]
    mons, inv = np.unique(agg, axis=0, return_inverse=True); inv = inv.ravel()
    byt = {}
    for h in heads: byt.setdefault(tier_of(h), []).append(h)
    tiers = sorted(byt); opts = [tier_options(t, byt[t]) for t in tiers]
    mats = []
    for t, opt in zip(tiers, opts):
        Mt = np.zeros((len(opt), nS), bool)
        for oi, cht in enumerate(opt):
            for h, pt in zip(byt[t], cht):
                for jj, k in heads[h].items(): Mt[oi, k] = bool(pt[jj])
        mats.append(Mt)
    if any(len(Mt) == 0 for Mt in mats): return key, []
    dims = [len(Mt) for Mt in mats]; NC = int(np.prod(dims))
    def zchunks():
        for c0 in range(0, NC, 4096):
            g = np.unravel_index(np.arange(c0, min(NC, c0 + 4096)), dims)
            Zc = np.zeros((len(g[0]), nS), bool)
            for Mt, gi in zip(mats, g): Zc |= Mt[gi]
            yield urows(Zc)
    import scipy.sparse as sps
    masks, minv = np.unique(Ex[:, :nS] > 0, axis=0, return_inverse=True); minv = minv.ravel()
    usedi = masks.astype(np.int32)
    Mx = sps.csr_matrix((np.array(Co, float), (minv, inv)), shape=(len(masks), len(mons)))
    degs = mons[:, T]; puren = mons[:, :T].sum(axis=1) == 0
    MV = np.exp(LOGS @ mons[:, :T].T.astype(float))                    # sizes x mons (n-part)
    best = {}
    hi = degs > 2; d2 = degs == 2; d1 = degs == 1; d0 = degs == 0
    keepV = []
    for Zc in zchunks():
        act = (usedi.astype(np.float32) @ (~Zc).T.astype(np.float32)) < 0.5     # masks x combos (BLAS)
        V = np.round(np.asarray((Mx.T @ act.astype(float)).T))         # combos x mons
        okr = ~(V[:, hi] != 0).any(axis=1)
        has2 = (V[:, d2] != 0).any(axis=1)
        good2 = has2 & ((V[:, d2 & ~puren] == 0).all(axis=1)) & ((V[:, d2 & puren] > 0).all(axis=1) if (d2 & puren).any() else False)
        has1 = (V[:, d1] != 0).any(axis=1)
        good1 = (~has2) & has1 & ((V[:, d1 & ~puren] == 0).all(axis=1)) & ((V[:, d1 & puren] > 0).all(axis=1) if (d1 & puren).any() else False)
        sel = np.nonzero(okr & (good2 | good1))[0]
        if not len(sel): continue
        Vs = urows(V[sel])
        for c1 in range(0, len(Vs), 2048):
            V_ = Vs[c1:c1 + 2048]
            A2 = (V_ * d2) @ MV.T; A1 = (V_ * d1) @ MV.T; A0 = (V_ * d0) @ MV.T          # rows x sizes
            with np.errstate(all="ignore"):
                disc = A1 * A1 - 4 * A2 * A0
                rq = np.where((A2 > 0) & (disc >= 0), (-A1 + np.sqrt(np.maximum(disc, 0))) / (2 * A2), -np.inf)
                rl = np.where((A2 == 0) & (A1 > 0), -A0 / A1, -np.inf)
            R = np.maximum(rq, rl)
            arg = R.argmax(axis=0); mx = R[arg, np.arange(R.shape[1])]
            for si in np.nonzero(np.isfinite(mx))[0]:
                if mx[si] > best.get(si, (-np.inf,))[0]:
                    row = V_[arg[si]]; nzm = np.nonzero(row)[0]
                    best[si] = (mx[si], tuple(sorted((tuple(int(x) for x in mons[mm]), int(row[mm])) for mm in nzm)))
    return key, best
if __name__ == "__main__":
    t0 = time.time(); cands = list(candidates()); print(f"T = {T}: {len(cands)} candidates", flush=True)
    gbest = {}; cnt = 0
    with Pool(NP) as pool:
        for k_, (key, best) in enumerate(pool.imap_unordered(work, cands, chunksize=4)):
            for si, (rt, r) in best.items():
                if rt > gbest.get(si, (-1e300,))[0]: gbest[si] = (rt, r, key)
            if k_ % 100 == 0: print(f"   {k_} ({time.time()-t0:.0f}s)", flush=True)
    win = {}
    for si, (rt, r, key) in gbest.items(): win.setdefault(r, []).append((SIZES[si], rt, key))
    print(f"family maximum attained by {len(win)} distinct values over {len(SIZES)} sizes ({time.time()-t0:.0f}s)")
    NSY = sp.symbols(f"n0:{T}"); WS = sp.Symbol("W")
    out = []
    for r, lst in sorted(win.items(), key=lambda kv: -len(kv[1])):
        expr = sum(v * WS**e[T] * sp.Mul(*[NSY[t]**e[t] for t in range(T)]) for e, v in r)
        print(f"  {len(lst):5d} sizes, e.g. {lst[0][0]} -> {lst[0][1]:.6g}; target {lst[0][2]}")
        print(f"     {sp.expand(expr)}", flush=True)
        out.append((str(sp.expand(expr)), lst))
    pickle.dump(out, open(f"ksp_family_T{T}.pkl", "wb"))
