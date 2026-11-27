"""STREAMING exact safe-side certificate (ksp_certify.py's tests) for large formula sets: each worker computes the hull
vertex values of its formulas (kshare_vertex.work) and certifies them at once, with a per-process cache; only open
values are returned.  Usage: ksp_stream_certify.py formulas.pkl "Q1;Q2;.." [nproc]"""
import sys, pickle, time, flint, sympy as sp
from multiprocessing import Pool
path = sys.argv[1]; QARG = sys.argv[2]; NP = int(sys.argv[3]) if len(sys.argv) > 3 else 2
sys.argv = [sys.argv[0], path, "1"]
import kshare_vertex as KV
T = KV.T
ns = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{t}": ns[t] for t in range(T)}; loc["W"] = W
Qs = [sp.expand(sp.sympify(q, locals=loc)) for q in QARG.split(";") if q.strip()]
Ls = []
for q in Qs:
    P = sp.Poly(q, W); assert P.degree() == 2 and P.LC() == 1
    b = -P.coeff_monomial(W); c = -P.coeff_monomial(1)
    cm = sp.Poly(sp.expand(c.subs({ns[t]: ns[t] + 1 for t in range(T)})), *ns)
    assert all(x >= 0 for x in cm.coeffs()), f"c of {q} not nonnegative in n - 1"
    Ls.append(sp.expand(b))
CW = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("w",), "lex"); GW = CW.gens()
CT = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("t",), "lex"); GT = CT.gens()
ENVW = {f"n{t}": 1 + GW[t] for t in range(T)}; ENVW["W"] = GW[T]
LT = [eval(str(L).replace("^", "**"), {}, {f"n{t}": 1 + GT[t] for t in range(T)}) + GT[T] for L in Ls]
QW = [eval(str(q).replace("^", "**"), {}, dict(ENVW)) for q in Qs]
POW = [[1 + 0 * GT[T]] for _ in LT]
def powk(j, d):
    while len(POW[j]) <= d: POW[j].append(POW[j][-1] * LT[j])
    return POW[j][d]
def subst(P, j):
    byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    out = 0 * GT[T]
    for d, cd in byd.items(): out += CT.from_dict(cd) * powk(j, d)
    return out
def nonneg(P): return all(c >= 0 for c in P.coeffs())
def sign(f):
    for q in QW:
        for s_ in (1, -1):
            r = f * s_
            if r == q or (q != 0 and (r % q) == 0 and (r // q).degrees() == (0,) * (T + 1) and all(c > 0 for c in (r // q).coeffs())): return s_
    for j in range(len(LT)):
        p = subst(f, j)
        if nonneg(p): return 1
        if nonneg(-p): return -1
    return 0
COMP = [1 + GW[t] for t in range(T)] + [GW[T]]
# constant lower bound of M: every b_k has nonnegative coefficients in m = n - 1 (checked below), so M >= b_k(m=0)
C0 = 0
for L_ in Ls:
    Lm = sp.Poly(sp.expand(L_.subs({ns[t]: ns[t] + 1 for t in range(T)})), *ns)
    if all(x >= 0 for x in Lm.coeffs()): C0 = max(C0, int(L_.subs({ns[t]: 1 for t in range(T)})))
SHIFT = [GW[t] for t in range(T)] + [GW[T] + C0]
def certify(v):
    """v: polynomial in KV.OUT (n, W).  returns 'one', 'fac', 'cmp' or None (open)"""
    P = v.compose(*COMP, ctx=CW)
    if nonneg(P): return "one"                     # all coefficients in (m, w) nonnegative: >= 0 for W >= 0
    if C0 > 0 and nonneg(P.compose(*SHIFT, ctx=CW)): return "one"   # >= 0 for W >= C0, and M >= C0
    for j in ORDER:
        if nonneg(subst(P, j)):
            HITS[j] += 1
            if sum(HITS) % 5000 == 0: ORDER.sort(key=lambda x: -HITS[x])
            return "one"
    c0, facs = P.factor(); sg = 1 if c0 > 0 else -1
    for f, e in facs:
        if e % 2 == 0: continue
        s_ = sign(f)
        if s_ == 0: sg = 0; break
        sg *= s_
    if sg == 1: return "fac"
    dd = P.to_dict()
    if P.degrees()[T] == 2:
        lc = sum(c for e, c in dd.items() if e[T] == 2 and not any(e[:T]))
        if lc > 0 and all(not any(e[:T]) for e, c in dd.items() if e[T] == 2):
            for q in QW:
                r = P - lc * q
                if any(nonneg(subst(r, j)) for j in range(len(LT))): return "cmp"
    return None
_G = None
def _fast(v):
    global _G
    if _G is None: _G = {**{f"n{t}": KV.OUT.gens()[t] for t in range(T)}, "W": KV.OUT.gens()[T]}
    P = eval(v.replace("^", "**"), {}, _G)
    return P if isinstance(P, flint.fmpz_mpoly) else P + 0 * KV.OUT.gens()[0]
def _parse(v):
    # canonical flint string in (n0..,W) -> dict, via flint's own evaluation of a small polynomial (values are short)
    P = eval(v.replace("^", "**"), {}, {**{f"n{t}": KV.OUT.gens()[t] for t in range(T)}, "W": KV.OUT.gens()[T]})
    if not isinstance(P, flint.fmpz_mpoly): P = P + 0 * KV.OUT.gens()[0]
    return P.to_dict().items()
CACHE = {}
HITS = [0] * len(LT); ORDER = list(range(len(LT)))
_orig_from = None
def job(item):
    _orig = KV.OUT.from_dict
    i, vals = KV.work(item)            # strings; parse back with flint's fast string-free route below
    vals = [_fast(v) for v in vals]; res = {"one": 0, "fac": 0, "cmp": 0, "hit": 0}; opn = []
    for v in vals:
        key_ = str(v)
        if key_ in CACHE: res["hit"] += 1; r = CACHE[key_]
        else:
            r = certify(v)
            if len(CACHE) < 50000: CACHE[key_] = r
            if r: res[r] += 1
        if r is None: opn.append(str(v))
    return i, len(vals), res, opn
if __name__ == "__main__":
    import gc, os
    t0 = time.time(); ck = path.replace(".pkl", "_stream_ckpt.pkl")
    state = pickle.load(open(ck, "rb")) if os.path.exists(ck) else {"done": set(), "tot": {"one": 0, "fac": 0, "cmp": 0, "hit": 0}, "nv": 0, "OPEN": {}}
    N = len(KV.F); BLK = 5000; blocks = [b for b in range(0, N, BLK) if b not in state["done"]]
    print(f"{N} formulas, {len(state['done'])} blocks done, {len(blocks)} to go", flush=True)
    gc.freeze()
    for b in blocks:
        items = [(i, KV.F[i][1]) for i in range(b, min(N, b + BLK))]
        with Pool(NP, maxtasksperchild=20) as pool:
            for (i, n_, res, opn) in pool.imap_unordered(job, items, chunksize=2):
                state["nv"] += n_
                for a in state["tot"]: state["tot"][a] += res[a]
                for v in opn: state["OPEN"].setdefault(v, []).append(i)
        state["done"].add(b); pickle.dump(state, open(ck + ".tmp", "wb")); os.replace(ck + ".tmp", ck)
        print(f"   block {b} done: {len(state['done'])}/{(N + BLK - 1)//BLK} blocks, {state['nv']} values, open distinct {len(state['OPEN'])} ({time.time()-t0:.0f}s)", flush=True)
    tot = state["tot"]; OPEN = state["OPEN"]
    print(f"{path}: {N} formulas, {state['nv']} vertex values; one {tot['one']}, factor-wise {tot['fac']}, comparison {tot['cmp']}, cache hits {tot['hit']}; OPEN distinct {len(OPEN)} ({time.time()-t0:.0f}s this run)")
    for v in list(OPEN)[:8]: print("   open:", sp.factor(sp.sympify(v.replace("^", "**"), locals=loc)))
    pickle.dump(OPEN, open(path.replace(".pkl", "_stream_open.pkl"), "wb"))
