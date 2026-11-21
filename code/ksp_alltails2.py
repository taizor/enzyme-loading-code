"""All tails of the class that rises at L-2, as level-1 right vectors at cut L-3, symbolic in a = n_{L-2}, b = n_{L-1},
c = n_L and W:  (two-variable generator letter on tier L-2: 144) x (single-variable generator letter at level 2 on tier
L-1: 24) x (level-2 last generator: 33).  Exact deduplication up to a positive constant factor.
Writes ksp_alltails2.pkl: {"tails": [(names list, kinds, [9 expanded exprs])], "a,b,c,W": symbols}.
Usage: ksp_alltails2.py"""
import sys, pickle, collections, sympy as sp
sys.argv = ["x", "4", "1"]
import ksp_l1class as A, ksp_l12class as B, ksp_tletters as TL
W, n, a, b, c = sp.symbols("W n a b c"); LET = A.LET
def nm(vb, ch): return "+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, x)) for x in ch)
L2 = [s for s in TL.STATES if s[0] + s[1] + s[2] == 2]
G2 = pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]
def key(v):
    """normal form up to a positive constant factor: divide by the (positive) gcd of all integer coefficients"""
    nz = [x for x in v if x != 0]
    if not nz: return None, 0
    g = abs(sp.gcd_list([sp.Poly(x, a, b, c, W).content() for x in nz]))
    return tuple(sp.expand(x / g) for x in v), 1
if __name__ == "__main__":
    cols = [(nm(*prov), tuple(sorted(v[0] for v in prov[0])), {L2[j] if isinstance(j, int) else j: sp.sympify(e).subs(n, c) for j, e in col.items()}) for prov, col in G2]
    # level-2 vectors at cut L-2: single-variable letter at level 2 on tier L-1, then the last generator
    V2 = {}
    for k, (Lt, (vb, ch)) in enumerate(LET["mid"]):
        if len(vb) != 1 or k not in B.GM: continue
        for ln, lk, col in cols:
            v = {}
            for (s, t), e in Lt.items():
                if s in L2 and t in L2 and t in col: v[s] = v.get(s, 0) + e.subs(n, b) * col[t]
            v = {s: sp.expand(e) for s, e in v.items() if sp.expand(e) != 0}
            if v: V2.setdefault(tuple(sorted((L2.index(s), str(e)) for s, e in v.items())), (v, nm(vb, ch), vb[0][0], ln, lk))
    print(len(V2), "distinct nonzero level-2 vectors at cut L-2", flush=True)
    out = {}; cnt = 0
    for k, (Lt, (vb, ch)) in enumerate(LET["mid"]):
        if len(vb) != 2 or k not in B.GM: continue
        rk = tuple(sorted(v[0] for v in vb)); rn = nm(vb, ch)
        ent = collections.defaultdict(list)
        for (s, t), e in Lt.items():
            if s in A.L1 and t in L2: ent[t].append((A.L1.index(s), e.subs(n, a)))
        for v, mn, mk, ln, lk in V2.values():
            r = [sp.Integer(0)] * 9
            for t, lst in ent.items():
                if t in v:
                    for i, e in lst: r[i] += e * v[t]
            r = [sp.expand(x) for x in r]; cnt += 1
            kk, s = key(r)
            if kk is None: continue
            if kk not in out: out[kk] = ([(rn, mn, ln)], (rk, mk, lk))
            else: out[kk][0].append((rn, mn, ln))
    print(cnt, "products,", len(out), "distinct nonzero tails up to a positive factor", flush=True)
    print(collections.Counter(v[1] for v in out.values()).most_common(12))
    pickle.dump({"tails": [(v[0], v[1], list(k)) for k, v in out.items()]}, open("ksp_alltails2.pkl", "wb"))
