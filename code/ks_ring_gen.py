"""Ring coordinates for kinase sharing with a general placement S (kinase list per tier as in kshare.spec).
Rows: zE (input kinase of tier 0 if 0 not in S), zK, P_t (top form of tier t < L), Q (= e_{U_L}), f_t.
Laws: E, K, F_t, U_t.  form(t, y) = P_t + sum_r (y_r - kappa_{t,r})(z_{kin r} - f_t)  (t < L);  Q - z_{kin 0} + sum_r y_r(z_{kin r} - f_L).
Block Laplace: blocks = tiers (+ their u_F) and one block per u_E, u_K, u_T.  Usage: ks_ring_gen.py formulas.pkl [stride]"""
import sys, pickle, re, random, itertools, collections
import numpy as np
def setup(d):
    T = d["T"]; kin = d["kin"]; L = T - 1
    laws = (["E"] if kin[0][0] == "E" else []) + ["K"] + [f"F{t}" for t in range(T)] + [f"U{t}" for t in range(T)]
    rows = (["zE"] if kin[0][0] == "E" else []) + ["zK"] + [f"f{t}" for t in range(T)] + [f"P{t}" for t in range(L)] + ["Q"]
    return dict(T=T, L=L, kin=kin, laws=laws, rows=rows)
def zk(k): return {"K": "zK", "E": "zE"}.get(k, f"P{k[1:]}" if k[0] == "T" else None)
def lk(k): return {"K": "K", "E": "E"}.get(k, f"U{k[1:]}" if k[0] == "T" else None)
def vecs(G, v, val):
    T, L, kin = G["T"], G["L"], G["kin"]
    if v[0] == "u":
        e = v[1]
        if e in ("K", "E"): return [({lk(e): 1}, {zk(e): 1}, 0)]
        if e[0] == "F": return [({e: 1}, {"f" + e[1:]: 1}, 0)]
        return [({f"U{e[1:]}": 1}, {f"P{e[1:]}": 1}, 0)]
    kind, t, lab = v[0], v[1], v[-1]; m = len(kin[t])
    if kind == "X": base = f"x{t}_{lab}"
    elif kind == "C": base = f"c{v[2]}{t}_{lab}"
    else: base = f"f{t}_{lab}"
    y = [val(f"{base}_{j}") for j in range(m)]
    row = collections.defaultdict(float)
    if t < L:
        row[f"P{t}"] += 1
        for r in range(m):
            dv = y[r] - val(f"k{t}_{r}"); row[zk(kin[t][r])] += dv; row[f"f{t}"] -= dv
    else:
        row["Q"] += 1; row[zk(kin[t][0])] -= 1
        for r in range(m): row[zk(kin[t][r])] += y[r]; row[f"f{t}"] -= y[r]
    if kind == "X": return [({f"U{t}": 1}, dict(row), 0)]
    if kind == "C":
        k = kin[t][v[2]]; r2 = dict(row); r2[zk(k)] = r2.get(zk(k), 0) + 1
        return [({f"U{t}": 1, lk(k): 1}, r2, 0), ({lk(k): 1}, {zk(k): 1}, 1)]
    r2 = dict(row); r2[f"f{t}"] = r2.get(f"f{t}", 0) + 1
    return [({f"U{t}": 1, f"F{t}": 1}, r2, 0), ({f"F{t}": 1}, {f"f{t}": 1}, 1)]
def colsum(G, vars_b, val, Wv, lc, rc):
    opts = [vecs(G, v, val) for v in vars_b]; tot = 0.0; seen = set()
    for ch in itertools.product(*[range(len(o)) for o in opts]):
        ids = [(vars_b[i], j) if j == 0 else ("car", tuple(sorted(opts[i][1][0].items()))) for i, j in enumerate(ch)]
        if len(set(ids)) < len(ids): continue
        sk = tuple(sorted(map(str, zip(ids, vars_b))))
        if sk in seen: continue
        seen.add(sk); cols = [opts[i][j] for i, j in enumerate(ch)]
        A = np.array([[c[0].get(n, 0) for n in lc] for c in cols], float)
        R = np.array([[c[1].get(n, 0) for n in rc] for c in cols], float)
        tot += np.linalg.det(A) * np.linalg.det(R) * Wv ** sum(c[2] for c in cols)
    return tot
def perm_sign(seq, order):
    idx = [order.index(x) for x in seq]; s = 1
    for i in range(len(idx)):
        for j in range(i + 1, len(idx)):
            if idx[i] > idx[j]: s = -s
    return s
PARMAP = lambda G: {**{"E": "zE", "K": "zK", f"U{G['L']}": "Q"}, **{f"U{t}": f"P{t}" for t in range(G["L"])}, **{f"F{t}": f"f{t}" for t in range(G["T"])}}
def blocks_of(pat):
    B = collections.OrderedDict()
    for v in pat:
        if v[0] == "u" and v[1][0] in "EKT": B.setdefault(("u", v[1]), []).append(v)
        else: B.setdefault(("tier", int(v[1][1:]) if v[0] == "u" else v[1]), []).append(v)
    return list(B.items())
def block_sum(G, pat, val, Wv):
    blocks = blocks_of(pat); laws, rows = G["laws"], G["rows"]
    cand = []
    for _, vb in blocks:
        lw, rw = set(), set()
        for v in vb:
            for lv, rv, _ in vecs(G, v, val): lw |= set(lv); rw |= {k for k, x in rv.items() if x != 0}
        cand.append((sorted(lw, key=laws.index), sorted(rw, key=rows.index)))
    def assign(which, allc):
        out = []
        def rec(i, used, acc):
            if i == len(blocks):
                if len(used) == len(allc): out.append(list(acc))
                return
            for comb in itertools.combinations([c for c in cand[i][which] if c not in used], len(blocks[i][1])):
                acc.append(list(comb)); rec(i + 1, used | set(comb), acc); acc.pop()
        rec(0, set(), []); return out
    LA = assign(0, laws); RA = assign(1, rows); par = PARMAP(G); tot = 0.0; terms = []; cache = {}
    for la in LA:
        sl = perm_sign([c for b in la for c in b], laws)
        for ra in RA:
            sr = perm_sign([c for b in ra for c in b], rows); prod = 1.0
            for bi, (bk, vb) in enumerate(blocks):
                k = (bi, tuple(la[bi]), tuple(ra[bi]))
                if k not in cache: cache[k] = colsum(G, vb, val, Wv, la[bi], ra[bi])
                prod *= cache[k]
                if prod == 0: break
            if abs(prod) > 1e-12:
                parallel = all(sorted(par[c] for c in la[b]) == sorted(ra[b]) for b in range(len(blocks)))
                terms.append((parallel, la, ra)); tot += sl * sr * prod
    return tot, terms
def cb(G, pat, val, Wv):
    blocks = [("all", list(pat))]
    return colsum(G, list(pat), val, Wv, G["laws"], G["rows"])
if __name__ == "__main__":
    d = pickle.load(open(sys.argv[1], "rb")); G = setup(d); F = d["formulas"]; stride = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    random.seed(1); bad = 0; badcb = 0; n = 0; stats = collections.Counter()
    for i, (pat, f) in enumerate(F):
        if i % stride: continue
        vals = {}
        def val(s):
            if s not in vals: vals[s] = random.uniform(-2, 2)
            return vals[s]
        Wv = 1.517; vals["W"] = Wv
        for s in set(re.findall(r"[A-Za-z]\w*", f)): val(s)
        fv = eval(f, {}, dict(vals)); n += 1
        c = cb(G, pat, val, Wv)
        if abs(c - fv) > 1e-7 * max(1, abs(fv)): badcb += 1
        s_, terms = block_sum(G, pat, val, Wv)
        if abs(s_ - fv) > 1e-7 * max(1, abs(fv)): bad += 1
        stats[(len(terms), all(t[0] for t in terms))] += 1
    print(f"{sys.argv[1]}: {n} formulas; CB in ring coordinates mismatches {badcb}; block-sum mismatches {bad}")
    for k in sorted(stats): print("   terms, all parallel:", k, stats[k])
