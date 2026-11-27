"""Branch-and-bound safe side for kinase sharing: no full vertex enumeration.
A universal formula is affine in every position coordinate.  At a hull corner a 1D group sits at 0 or n_t (y = n_t b,
b in {0,1}) and a 2D group at (0,0), (n_t,0), (0,n_t) (b1, b2 in {0,1}, b1 b2 = 0), so the corner values are those of
    f = sum_A P_A(n, W) prod_{a in A} b_a     (A: sets of indicators, at most one per 2D group).
Node test: for some candidate form K_j, every P_A(n = 1 + m, W = K_j + t) has only nonnegative coefficients in (m, t);
then f >= 0 at every corner below the node for all W >= K_j, hence for W >= max_j K_j.  Otherwise branch on the group
that occurs in most failing P_A (all its corners) and recurse.  Leaves (no group left) that fail are written to
<pkl>_bbopen.pkl (as vertex-value strings in n0.., W) for kshare_factor.py / kshare_rest.py.
Usage: kshare_bb.py formulas.pkl "K1;K2;..." [nproc]"""
import sys, re, pickle, time, flint, sympy as sp
from multiprocessing import Pool
path = sys.argv[1]; d = pickle.load(open(path, "rb")); T, m = d["T"], d["m"]; F = d["formulas"]
NP = int(sys.argv[3]) if len(sys.argv) > 3 else 2
import os; RD = int(os.environ.get('REBASE_DEPTH', '1'))   # base-corner search only at depth <= RD (-1: never)
OUT = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); GO = OUT.gens()
CT = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("t",), "lex"); GT = CT.gens()
loc = {f"n{t}": sp.Symbol(f"n{t}") for t in range(T)}
Ks = [sp.expand(sp.sympify(k, locals=loc)) for k in sys.argv[2].split(";")]
NM = [1 + GT[t] for t in range(T)]
KT = [eval(str(k).replace("^", "**"), {}, {f"n{t}": NM[t] for t in range(T)}) + GT[T] for k in Ks]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*"); TERM = re.compile(r"\s*([+-])\s*")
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
def _neg(Q): return Q != 0 and any(c < 0 for c in Q.coeffs())
def _bad(g):
    """g: key -> [Q_j] ; number of failing keys for the best j (0 = certified)."""
    return min(sum(1 for Q in g.values() if _neg(Q[j])) for j in range(len(Ks)))
def _rebase(g, h, kind, base):
    """re-expand the indicators of group h around another base corner (kind 1: 1D, base 1; kind 2: base 0 -> corner
    (n,0), base 1 -> corner (0,n)).  New indicator labels: (h, 'z') for the old base (0 or (0,0)), (h, 'o') for the
    other 2D corner."""
    out = {}
    def put(k, Q, sgn=1):
        k = tuple(sorted(k, key=str))
        if k in out: out[k] = [a + sgn * b for a, b in zip(out[k], Q)]
        else: out[k] = [sgn * b for b in Q]
    parts = {}
    for k, Q in g.items():
        hs = [x for x in k if x[0] == h]; rest = tuple(x for x in k if x[0] != h)
        parts.setdefault(rest, {})[hs[0][1] if hs else None] = Q
    for rest, p in parts.items():
        zero = [0 * GT[0]] * len(Ks)
        g0 = p.get(None, zero)
        if kind == 1:
            h1 = p.get(0, zero)
            put(rest, [a + b for a, b in zip(g0, h1)]); put(rest + ((h, "z"),), h1, -1)
        else:
            h1, h2 = p.get(0, zero), p.get(1, zero)
            hb, ho = (h1, h2) if base == 0 else (h2, h1)
            put(rest, [a + b for a, b in zip(g0, hb)]); put(rest + ((h, "z"),), hb, -1)
            put(rest + ((h, "o"),), [a - b for a, b in zip(ho, hb)])
    return {k: v for k, v in out.items() if any(x != 0 for x in v)}
def node_ok(f, gs=()):
    """f: key -> (P, [Q_j]).  Certified if, around some base corner per group (greedy search), every coefficient
    polynomial has nonnegative coefficients for one form j."""
    g = {k: Q for k, (P, Q) in f.items()}
    cur = _bad(g)
    if cur == 0: return True
    for h, t in gs:
        opts = [(1, 0)] if m[t] == 1 else [(2, 0), (2, 1)]
        best = None
        for kind, base in opts:
            g2 = _rebase(g, h, kind, base); b2 = _bad(g2)
            if b2 < cur and (best is None or b2 < best[0]): best = (b2, g2)
        if best is not None:
            cur, g = best
            if cur == 0: return True
    return False
def add(a, b): return (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])])
def work(item):
    i, c = item
    terms = parse(c); f = {}
    for cf, ex in terms:
        key = []; base = [0] * (T + 1); dead = False; seen2d = {}
        for nm, p in ex.items():
            if nm == "W": base[T] += p; continue
            head, t, j = ginfo(nm); base[t] += p
            if m[t] == 2:
                if head in seen2d and seen2d[head] != j: dead = True; break
                seen2d[head] = j
            key.append((head, j))
        if dead: continue
        key = tuple(sorted(set(key)))
        f[key] = f.get(key, 0) + cf * OUT.from_dict({tuple(base): 1})
    f = {k: (v, [v.compose(*NM, KT[j], ctx=CT) for j in range(len(Ks))]) for k, v in f.items() if v != 0}
    groups = sorted({(h, ginfo(h + "_0")[1]) for k in f for h, _ in k})
    stats = [0, 0]; leaves = []
    def rec(f, gs, depth=0):
        stats[0] += 1
        if not f or node_ok(f, gs if depth <= RD else ()): return
        if not gs:
            leaves.append(str(f[()][0] if () in f else 0 * GO[0])); return
        cnt = {}
        for k in f:
            for h, _ in k: cnt[h] = cnt.get(h, 0) + 1
        g = max(gs, key=lambda x: cnt.get(x[0], 0)); h, t = g; rest = [x for x in gs if x != g]
        choices = [None, 0] if m[t] == 1 else [None, 0, 1]
        for ch in choices:
            nf = {}
            for k, P in f.items():
                hs = [x for x in k if x[0] == h]
                if hs and (ch is None or hs[0][1] != ch): continue
                nk = tuple(x for x in k if x[0] != h)
                nf[nk] = add(nf[nk], P) if nk in nf else P
            rec({k: v for k, v in nf.items() if v[0] != 0}, rest, depth + 1)
    rec(f, groups)
    return i, stats[0], leaves
if __name__ == "__main__":
    t0 = time.time(); nodes = 0; openv = {}; nopen = 0; root = 0
    with Pool(NP, maxtasksperchild=20) as pool:
        for k, (i, nn, lv) in enumerate(pool.imap_unordered(work, [(i, c) for i, (_, c) in enumerate(F)], chunksize=20)):
            nodes += nn; root += (nn == 1); nopen += bool(lv)
            for v in lv: openv.setdefault(v, []).append(i)
            if (k + 1) % 10000 == 0: print(f"   {k+1}/{len(F)}: nodes {nodes}, open leaves {len(openv)} ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(list(openv), open(path.replace(".pkl", "_bbopen.pkl"), "wb"))
    print(f"{path}: {len(F)} formulas, settled at the root {root}, nodes {nodes}; formulas with open leaves {nopen}, "
          f"distinct open leaf values {len(openv)} ({time.time()-t0:.0f}s)", flush=True)
