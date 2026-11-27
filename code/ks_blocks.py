"""General block-Laplace formula for kinase-ends sharing in ring coordinates: blocks = tiers (species + u_F of the tier)
and one block per u_K / u_T_t.  Coefficient = sum over assignments of law and row coordinates to blocks of
sign * prod_blocks M_b.  For every pattern: verify against the universal formula, and record which assignments contribute
(parallel = the row assignment is the law assignment under K<->Pm, U_t<->P_t, U_L<->Q, F_t<->f_t).
Usage: ks_blocks.py ksu_T3_02.pkl [stride]"""
import sys, pickle, re, random, itertools, collections
import numpy as np
from ks_ring import vecs, coords, perm_sign, is_tight
PAR = lambda T: {**{"K": "Pm", f"U{T-1}": "Q"}, **{f"U{t}": f"P{t}" for t in range(T - 1)}, **{f"F{t}": f"f{t}" for t in range(T)}}
def blocks_of(pat, T):
    B = collections.OrderedDict()
    for v in pat:
        if v[0] == "u" and (v[1] == "K" or v[1][0] == "T"): B.setdefault(("u", v[1]), []).append(v)
        else:
            t = int(v[1][1:]) if v[0] == "u" else v[1]; B.setdefault(("tier", t), []).append(v)
    return list(B.items())
def cand(bkey, T):
    L = T - 1
    if bkey[0] == "u":
        e = bkey[1]
        return (["K"], ["Pm"]) if e == "K" else ([f"U{e[1:]}"], [f"P{e[1:]}"])
    t = bkey[1]
    if t < L:
        lw = [f"U{t}", f"F{t}"] + (["K"] if t == 0 else [f"U{t-1}"])
        rw = [f"P{t}", f"f{t}"] + (["Pm"] if t == 0 else [f"P{t-1}"])
    else:
        lw = [f"U{L}", f"F{L}", f"U{L-1}", "K"]; rw = ["Q", f"f{L}", f"P{L-1}", "Pm"]
    return lw, rw
def block_M(vars_b, T, val, Wv, lc, rc):
    opts = [vecs(v, T, val, None) for v in vars_b]; tot = 0.0; seen = set()
    for ch in itertools.product(*[range(len(o)) for o in opts]):
        ids = [(vars_b[i], j) if j == 0 else ("carrier", tuple(sorted(opts[i][1][0].items()))) for i, j in enumerate(ch)]
        if len(set(ids)) < len(ids): continue
        sk = tuple(sorted(map(str, zip(ids, vars_b))))
        if sk in seen: continue
        seen.add(sk); cols = [opts[i][j] for i, j in enumerate(ch)]
        A = np.array([[c[0].get(n, 0) for n in lc] for c in cols], float)
        R = np.array([[c[1].get(n, 0) for n in rc] for c in cols], float)
        tot += np.linalg.det(A) * np.linalg.det(R) * Wv ** sum(c[2] for c in cols)
    return tot
def assignments(blocks, T, which):
    laws, rows = coords(T); allc = laws if which == 0 else rows
    sizes = [len(b[1]) for b in blocks]; cands = [cand(b[0], T)[which] for b in blocks]
    out = []
    def rec(i, used, acc):
        if i == len(blocks):
            if len(used) == len(allc): out.append(list(acc))
            return
        for comb in itertools.combinations([c for c in cands[i] if c not in used], sizes[i]):
            acc.append(list(comb)); rec(i + 1, used | set(comb), acc); acc.pop()
    rec(0, set(), []); return out
def block_sum(pat, T, val, Wv):
    laws, rows = coords(T); blocks = blocks_of(pat, T); tot = 0.0; terms = []
    LA = assignments(blocks, T, 0); RA = assignments(blocks, T, 1); par = PAR(T)
    Mcache = {}
    for la in LA:
        sl = perm_sign([c for b in la for c in b], laws)
        for ra in RA:
            sr = perm_sign([c for b in ra for c in b], rows); prod = 1.0
            for bi, (bk, vb) in enumerate(blocks):
                kk = (bi, tuple(la[bi]), tuple(ra[bi]))
                if kk not in Mcache: Mcache[kk] = block_M(vb, T, val, Wv, la[bi], ra[bi])
                prod *= Mcache[kk]
                if prod == 0: break
            if abs(prod) > 1e-12:
                parallel = all(sorted(par[c] for c in la[b]) == sorted(ra[b]) for b in range(len(blocks)))
                terms.append((parallel, sl * sr)); tot += sl * sr * prod
    return tot, terms
if __name__ == "__main__":
    d = pickle.load(open(sys.argv[1], "rb")); T = d["T"]; F = d["formulas"]; stride = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    random.seed(11); stats = collections.Counter(); bad = 0; n = 0
    for i, (pat, f) in enumerate(F):
        if i % stride: continue
        vals = {}
        def val(s):
            if s not in vals: vals[s] = random.uniform(-2, 2)
            return vals[s]
        Wv = 1.613; vals["W"] = Wv
        for s in set(re.findall(r"[A-Za-z]\w*", f)) | {f"k{t}_0" for t in range(T - 1)}: val(s)
        fv = eval(f, {}, dict(vals)); s_, terms = block_sum(pat, T, val, Wv); n += 1
        if abs(s_ - fv) > 1e-7 * max(1, abs(fv)): bad += 1
        cl = "tight" if is_tight(pat, T) else "other"
        stats[(cl, len(terms), tuple(sorted(set((p, sg) for p, sg in terms))))] += 1
    print(f"T = {T}: {n} patterns, block-formula mismatches {bad}")
    for k in sorted(stats, key=str): print("  ", k, stats[k])
