"""Fast hull vertex values for kinase sharing (same output as kshare_scan.py's build step, written to <pkl>_V.pkl).
Every universal formula is affine in each position coordinate, so a corner value is a sum over the terms compatible with
the corner: a 1D group (species or kappa of a one-route tier) sits at 0 or n_t; a 2D group sits at a triangle corner
(0,0), (n_t,0), (0,n_t) (a term using both coordinates of one 2D group vanishes at every corner).  The term list is split
recursively group by group; each coordinate set to n_t multiplies the term by n_t.  Values are canonical flint strings
in (n0..n_{T-1}, W).
Usage: kshare_vertex.py formulas.pkl [nproc]"""
import sys, re, pickle, time, flint
from multiprocessing import Pool
path = sys.argv[1]; NP = int(sys.argv[2]) if len(sys.argv) > 2 else 2
d = pickle.load(open(path, "rb")); T, m = d["T"], d["m"]; F = d["formulas"]
OUT = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
ALL = sorted(set().union(*[set(NAME.findall(c)) for _, c in F])) if F else []
CTX = flint.fmpz_mpoly_ctx.get(tuple(ALL), "lex"); GEN = dict(zip(ALL, CTX.gens())); IDX = {nm: k for k, nm in enumerate(ALL)}
TERM = re.compile(r"\s*([+-])\s*")
def parse_terms(c):
    """expanded symengine sum (no parentheses) -> [(int coeff, {name index: exponent})]"""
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
            else: k = IDX[b]; ex[k] = ex.get(k, 0) + p
        out.append((cf, ex))
    return out
def ginfo(st):
    head, j = st.rsplit("_", 1)
    t = int(head[1:].split("_")[0]) if st[0] == "k" else int(head.split("_")[0][-1])
    return head, t, int(j)
def work(item):
    i, c = item
    names = sorted(set(NAME.findall(c)))
    terms_raw = parse_terms(c)
    if not terms_raw: return i, set()
    if all(not ex for _, ex in terms_raw):
        tot = sum(cf for cf, _ in terms_raw)
        return i, ({str(OUT.from_dict({(0,) * (T + 1): tot}))} if tot else set())
    iW = IDX["W"] if "W" in names else None
    groups = {}
    for nm in names:
        if nm == "W": continue
        head, t, j = ginfo(nm); groups.setdefault((head, t), {})[j] = IDX[nm]
    glist = sorted(groups.items())
    terms = []; NA = len(ALL)
    for cf, ex in terms_raw:
        e = [0] * NA
        for k, p in ex.items(): e[k] += p
        base = [0] * (T + 1)
        if iW is not None: base[T] = e[iW]
        terms.append((cf, tuple(e), tuple(base)))
    out = set()
    def rec(gi, ts):
        if not ts: return
        if gi == len(glist):
            acc = {}
            for cf, e, base in ts: acc[base] = acc.get(base, 0) + cf
            acc = {k: v for k, v in acc.items() if v}
            if acc: out.add(str(OUT.from_dict(acc)))
            return
        (head, t), coords = glist[gi]
        if m[t] == 1:
            k = coords.get(0)
            rec(gi + 1, [x for x in ts if x[1][k] == 0])                       # at 0
            nxt = []
            for cf, e, base in ts:                                             # at n_t
                b = list(base); b[t] += e[k]; nxt.append((cf, e, tuple(b)))
            rec(gi + 1, nxt)
        else:
            ka, kb = coords.get(0), coords.get(1)
            ea = lambda e: e[ka] if ka is not None else 0
            eb = lambda e: e[kb] if kb is not None else 0
            ts = [x for x in ts if not (ea(x[1]) and eb(x[1]))]
            rec(gi + 1, [x for x in ts if not ea(x[1]) and not eb(x[1])])      # (0,0)
            for sel in (ea, eb):                                              # (n,0), (0,n)
                oth = eb if sel is ea else ea; nxt = []
                for cf, e, base in ts:
                    if oth(e): continue
                    b = list(base); b[t] += sel(e); nxt.append((cf, e, tuple(b)))
                rec(gi + 1, nxt)
    rec(0, terms)
    return i, out
if __name__ == "__main__":
    t0 = time.time(); V = {}
    with Pool(NP, maxtasksperchild=10) as pool:
        for k, (i, out) in enumerate(pool.imap_unordered(work, [(i, c) for i, (_, c) in enumerate(F)], chunksize=20)):
            for v in out: V.setdefault(v, []).append(i)
            if (k + 1) % 5000 == 0: print(f"   {k+1}/{len(F)} formulas, {len(V)} values ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(V, open(path.replace(".pkl", "_V.pkl"), "wb"))
    print(f"{path}: {len(F)} formulas, {len(V)} distinct vertex values ({time.time()-t0:.0f}s)", flush=True)
