"""Streaming, resumable safe-side check for kinase sharing (no stored universal formulas).
For every matchable pattern (kshare_gen.gen, sorted, cut into chunks): symbolic coefficient (kshare_univ.symbolic) ->
hull vertex values (multi-affine splitting, as kshare_vertex.py) -> exact test: some form K_j makes the value's
coefficients nonnegative in (m = n - 1, t = W - K_j) (as kshare_safe.py).  Values failing every form are written to
<out>/chunk_<k>.pkl; finished chunks are skipped on restart.  Merge with --merge -> <out>/open.pkl (vertex-value strings)
for kshare_factor.py (IN=...).  Per-worker caches avoid re-testing repeated values.
Usage: kshare_stream.py T "S" "K1;K2;.." outdir [nproc] [chunk]      |   kshare_stream.py --merge outdir"""
import sys, os, re, pickle, time, flint, sympy as sp
from multiprocessing import Pool
if sys.argv[1] == "--merge":
    d = sys.argv[2]; allv = {}; n = 0; stats = [0, 0, 0]
    for f in sorted(os.listdir(d)):
        if f.startswith("chunk_"):
            r = pickle.load(open(os.path.join(d, f), "rb")); n += 1
            for v in r["open"]: allv[v] = 1
            for k in range(3): stats[k] += r["stats"][k]
    pickle.dump(list(allv), open(os.path.join(d, "open.pkl"), "wb"))
    print(f"{n} chunks: patterns {stats[0]}, nonzero {stats[1]}, vertex values tested (with repeats) {stats[2]}; distinct open {len(allv)}")
    sys.exit(0)
import kshare_univ as U, kshare_gen as GEN
T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",")}; Sx = U.setup(T, S); m = Sx["m"]
OUTD = sys.argv[4]; NP = int(sys.argv[5]) if len(sys.argv) > 5 else 2; CH = int(sys.argv[6]) if len(sys.argv) > 6 else 2000
OUT = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex")
CT = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("t",), "lex"); GT = CT.gens()
NM = [1 + GT[t] for t in range(T)]
loc = {f"n{t}": sp.Symbol(f"n{t}") for t in range(T)}
Ks = [sp.expand(sp.sympify(k, locals=loc)) for k in sys.argv[3].split(";")]
KT = [eval(str(k).replace("^", "**"), {}, {f"n{t}": NM[t] for t in range(T)}) + GT[T] for k in Ks]
TERM = re.compile(r"\s*([+-])\s*")
def ginfo(st):
    head, j = st.rsplit("_", 1)
    t = int(head[1:].split("_")[0]) if st[0] == "k" else int(head.split("_")[0][-1])
    return head, t, int(j)
def parse(c):
    c = c.strip(); out = []
    if not c or c == "0": return out
    if c[0] not in "+-": c = "+" + c
    parts = TERM.split(c)[1:]
    for sg, tm in zip(parts[0::2], parts[1::2]):
        cf = 1 if sg == "+" else -1; ex = {}
        for fac in tm.replace("**", "^").split("*"):
            if "^" in fac: b, p = fac.split("^"); p = int(p)
            else: b, p = fac, 1
            if b[0].isdigit(): cf *= int(b) ** p
            else: ex[b] = ex.get(b, 0) + p
        out.append((cf, ex))
    return out
def vertex_values(c):
    terms = parse(c)
    if not terms: return set()
    names = sorted({nm for _, ex in terms for nm in ex if nm != "W"})
    groups = {}
    for nm in names:
        head, t, j = ginfo(nm); groups.setdefault((head, t), {})[j] = nm
    glist = sorted(groups.items())
    ts0 = []
    for cf, ex in terms:
        base = [0] * (T + 1); base[T] = ex.get("W", 0); ts0.append((cf, ex, tuple(base)))
    out = set()
    def rec(gi, ts):
        if not ts: return
        if gi == len(glist):
            acc = {}
            for cf, ex, base in ts: acc[base] = acc.get(base, 0) + cf
            acc = {k: v for k, v in acc.items() if v}
            if acc: out.add(str(OUT.from_dict(acc)))
            return
        (head, t), coords = glist[gi]
        if m[t] == 1:
            nm = coords.get(0)
            rec(gi + 1, [x for x in ts if not x[1].get(nm)])
            nxt = []
            for cf, ex, base in ts:
                b = list(base); b[t] += ex.get(nm, 0); nxt.append((cf, ex, tuple(b)))
            rec(gi + 1, nxt)
        else:
            na, nb = coords.get(0), coords.get(1)
            ea = lambda ex: ex.get(na, 0) if na else 0
            eb = lambda ex: ex.get(nb, 0) if nb else 0
            ts = [x for x in ts if not (ea(x[1]) and eb(x[1]))]
            rec(gi + 1, [x for x in ts if not ea(x[1]) and not eb(x[1])])
            for sel, oth in ((ea, eb), (eb, ea)):
                nxt = []
                for cf, ex, base in ts:
                    if oth(ex): continue
                    b = list(base); b[t] += sel(ex); nxt.append((cf, ex, tuple(b)))
                rec(gi + 1, nxt)
    rec(0, ts0)
    return out

def vertex_values2(c):
    """same values as vertex_values, faster: per term a tuple of its exponents per position coordinate, recursion on
    index lists, leaves accumulated as (n-exponent tuple + W exponent) -> coefficient."""
    terms = parse(c)
    if not terms: return set()
    names = sorted({nm for _, ex in terms for nm in ex if nm != "W"})
    groups = {}
    for nm in names:
        head, t, j = ginfo(nm); groups.setdefault((head, t), {})[j] = nm
    glist = sorted(groups.items()); col = {}; spec = []
    for g, ((head, t), coords) in enumerate(glist):
        cs = [coords.get(0), coords.get(1)] if m[t] == 2 else [coords.get(0)]
        idx = []
        for nm in cs:
            if nm is None: idx.append(None)
            else: col[nm] = len(col); idx.append(col[nm])
        spec.append((t, idx))
    NC = len(col); cf = []; E = []; B = []
    for c_, ex in terms:
        v = [0] * NC
        for nm, p in ex.items():
            if nm != "W": v[col[nm]] = p
        cf.append(c_); E.append(v); B.append(ex.get("W", 0))
    out = set(); Tn = T
    def rec(gi, items):          # items: list of (term index, n-exponent tuple)
        if not items: return
        if gi == len(spec):
            acc = {}
            for k, ne in items:
                key = ne + (B[k],); acc[key] = acc.get(key, 0) + cf[k]
            fz = frozenset((k, v) for k, v in acc.items() if v)
            if fz: out.add(fz)
            return
        t, idx = spec[gi]
        if len(idx) == 1:
            a = idx[0]
            rec(gi + 1, [(k, ne) for k, ne in items if E[k][a] == 0])
            rec(gi + 1, [(k, ne[:t] + (ne[t] + E[k][a],) + ne[t + 1:]) for k, ne in items])
        else:
            a, b = idx
            ea = (lambda k: E[k][a]) if a is not None else (lambda k: 0)
            eb = (lambda k: E[k][b]) if b is not None else (lambda k: 0)
            its = [(k, ne) for k, ne in items if not (ea(k) and eb(k))]
            rec(gi + 1, [(k, ne) for k, ne in its if not ea(k) and not eb(k)])
            rec(gi + 1, [(k, ne[:t] + (ne[t] + ea(k),) + ne[t + 1:]) for k, ne in its if not eb(k)])
            rec(gi + 1, [(k, ne[:t] + (ne[t] + eb(k),) + ne[t + 1:]) for k, ne in its if not ea(k)])
    rec(0, [(k, (0,) * Tn) for k in range(len(terms))])
    return {str(OUT.from_dict(dict(fz))) for fz in out}
CACHE = {}
CW = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("w",), "lex"); GW = CW.gens()
ENVW = {f"n{t}": 1 + GW[t] for t in range(T)}; ENVW["W"] = GW[T]
POW = [[1 + 0 * GT[T]] for _ in KT]
K1 = [int(k.subs({sp.Symbol(f"n{t}"): 1 for t in range(T)})) for k in Ks]     # K_j at n = 1
def powk(j, d):
    while len(POW[j]) <= d: POW[j].append(POW[j][-1] * KT[j])
    return POW[j][d]
def fsign(f):
    """sign of an irreducible factor (in m, w) for W >= max_j K_j: +1 / -1 if f(K_j + t) or -f(K_j + t) has only
    nonnegative coefficients for some j, else 0."""
    byd = {}
    for e, c in f.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    for j in range(len(KT)):
        Q = 0 * GT[T]
        for d, cd in byd.items(): Q += CT.from_dict(cd) * powk(j, d)
        cs = Q.coeffs()
        if all(c >= 0 for c in cs): return 1
        if all(c <= 0 for c in cs): return -1
    return 0
def safe(v):
    """exact: some j with all coefficients of value(n = 1 + m, W = K_j + t) >= 0 (cached powers of K_j + t);
    forms whose value is negative at m = 0, t = 0 are skipped (a nonnegative-coefficient polynomial is >= 0 there)."""
    r = CACHE.get(v)
    if r is not None: return r
    if len(CACHE) > 150000: CACHE.clear()
    P = eval(v.replace("^", "**"), {}, dict(ENVW))
    if not isinstance(P, flint.fmpz_mpoly): P = P + 0 * GW[0]
    byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    at1 = {d: sum(x for e, x in cd.items() if not any(e)) for d, cd in byd.items()}      # coefficient at m = 0
    r = None
    c0, facs = P.factor(); sgn = 1 if c0 > 0 else -1
    for f, e in facs:                        # factor-wise first: low W-degree, cheap substitutions
        sf = fsign(f)
        if sf == 0: sgn = 0; break
        if e % 2: sgn *= sf
    if sgn == 1: CACHE[v] = True; return True
    r = False
    for j in sorted(range(len(KT)), key=lambda j: -K1[j]):
        if sum(c * K1[j] ** d for d, c in at1.items()) < 0: continue
        Q = 0 * GT[T]
        for d, cd in byd.items(): Q += CT.from_dict(cd) * powk(j, d)
        if all(c >= 0 for c in Q.coeffs()): r = True; break
    CACHE[v] = r; return r

# ---- factor-first path: a formula is safe if every irreducible factor of odd exponent has a constant sign over its
# ---- own hull corners (for W >= max K_j) and the signs multiply to +; else fall back to all vertex values.
PCTX = {}; FCACHE = {}
def to_poly(c):
    terms = parse(c)
    names = tuple(sorted({nm for _, ex in terms for nm in ex}))
    ctx = PCTX.get(names)
    if ctx is None:
        if len(PCTX) > 2000: PCTX.clear()
        ctx = flint.fmpz_mpoly_ctx.get(names, "lex"); PCTX[names] = ctx
    ix = {nm: k for k, nm in enumerate(names)}; d = {}
    for cf, ex in terms:
        e = [0] * len(names)
        for nm, p in ex.items(): e[ix[nm]] += p
        d[tuple(e)] = d.get(tuple(e), 0) + cf
    return ctx.from_dict({k: v for k, v in d.items() if v}) if d else None
def neg(v):
    return str(-(eval(v.replace("^", "**"), {}, {**{f"n{t}": OUT.gens()[t] for t in range(T)}, "W": OUT.gens()[T]}) + 0 * OUT.gens()[0]))
def fsign_factor(fs):
    r = FCACHE.get(fs)
    if r is not None: return r
    if len(FCACHE) > 100000: FCACHE.clear()
    vals = vertex_values2(fs); pos = all(safe(v) for v in vals)
    r = 1 if pos else (-1 if all(safe(neg(v)) for v in vals) else 0)
    FCACHE[fs] = r; return r
def formula_safe(c):
    P = to_poly(c) if isinstance(c, str) else c
    if P is None or P == 0: return True
    c0, facs = P.factor(); sg = 1 if c0 > 0 else -1
    for f, e in facs:
        if e % 2 == 0: continue
        s_ = fsign_factor(str(f))
        if s_ == 0: return False
        sg *= s_
    return sg == 1
FACTOR_FIRST = os.environ.get("FACTOR_FIRST", "1") == "1"

# ---- symbolic coefficient directly in flint (rows built from flint generators; same Cauchy-Binet sum as kshare_univ)
def _allnames():
    nm = ["W"]
    for t in range(T):
        mt = m[t]; nr = len(Sx["kin"][t])
        for j in range(mt):
            nm.append(f"k{t}_{j}")
            for lab in (1, 2):
                nm.append(f"x{t}_{lab}_{j}"); nm.append(f"f{t}_{lab}_{j}")
                for r in range(nr): nm.append(f"c{r}{t}_{lab}_{j}")
    return sorted(set(nm))
FNAMES = _allnames(); FCTX = flint.fmpz_mpoly_ctx.get(tuple(FNAMES), "lex"); FG = dict(zip(FNAMES, FCTX.gens()))
class FRows(U.Rows):
    def sym(self, base, mm): return [FG[f"{base}_{j}"] for j in range(mm)]
def det_flint(M):
    n = len(M); memo = {}
    def rec(r, mask):
        if r == n: return 1
        key = (r, mask)
        if key in memo: return memo[key]
        tot = 0
        for cc in range(n):
            if mask >> cc & 1:
                a = M[r][cc]
                if not (isinstance(a, int) and a == 0) and a != 0:
                    kk = bin(mask & ((1 << cc) - 1)).count("1")
                    sub = rec(r + 1, mask & ~(1 << cc))
                    if not (isinstance(sub, int) and sub == 0):
                        tot = tot + (a * sub if kk % 2 == 0 else -(a * sub))
        memo[key] = tot; return tot
    return rec(0, (1 << n) - 1)
def symbolic_flint(p):
    rows = FRows(Sx); tot = 0 * FG["W"]
    for cs, dl, kW in U.cb_terms(Sx, p):
        d = det_flint([rows.row(c) for c in cs])
        if not (isinstance(d, int) and d == 0): tot += dl * d * FG["W"] ** kW
    return tot
PATS = None
def work(k):
    fn = os.path.join(OUTD, f"chunk_{k:05d}.pkl")
    if os.path.exists(fn): return k, None
    st = [0, 0, 0]; op = set()
    for p in PATS[k * CH:(k + 1) * CH]:
        st[0] += 1
        g = symbolic_flint(p)
        if g == 0: continue
        st[1] += 1
        if FACTOR_FIRST and formula_safe(g): continue
        for v in vertex_values2(str(g)):
            st[2] += 1
            if not safe(v): op.add(v)
    pickle.dump({"open": list(op), "stats": st}, open(fn + ".tmp", "wb")); os.replace(fn + ".tmp", fn)
    return k, (st, len(op))
def patterns_sorted():
    return sorted(set(tuple(sorted(p, key=str)) for p in GEN.gen(Sx)), key=str)
if __name__ == "__main__":
    os.makedirs(OUTD, exist_ok=True)
    if len(sys.argv) > 7 and sys.argv[7] == "--chunk":          # worker: one chunk, then exit (memory is returned)
        PATS = patterns_sorted(); k = int(sys.argv[8]); r = work(k)[1]
        if r: print(f"   chunk {k}: patterns {r[0][0]}, nonzero {r[0][1]}, values {r[0][2]}, open {r[1]}", flush=True)
        sys.exit(0)
    import subprocess
    t0 = time.time(); PATS = patterns_sorted(); nch = (len(PATS) + CH - 1) // CH
    print(f"T = {T}, S = {sorted(S)}: {len(PATS)} matchable patterns, {nch} chunks of {CH} ({time.time()-t0:.0f}s)", flush=True)
    todo = [k for k in range(nch) if not os.path.exists(os.path.join(OUTD, f"chunk_{k:05d}.pkl"))]; running = {}; failed = []
    while todo or running:
        while todo and len(running) < NP:
            k = todo.pop(0)
            running[k] = subprocess.Popen([sys.executable, "-u", sys.argv[0]] + sys.argv[1:7] + ["--chunk", str(k)])
        time.sleep(2)
        for k, pr in list(running.items()):
            if pr.poll() is not None:
                del running[k]
                if pr.returncode != 0: failed.append(k); print(f"   chunk {k} FAILED (exit {pr.returncode})", flush=True)
                else: print(f"   [{nch - len(todo) - len(running)}/{nch}, {time.time()-t0:.0f}s]", flush=True)
    print(f"finished ({time.time()-t0:.0f}s); failed chunks {failed}", flush=True)
