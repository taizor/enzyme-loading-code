"""Universal formulas for kinase sharing KS (K on tier A and on tier B; A's top form also phosphorylates B).
Variables of a monomial: free parts u_K, u_F1, u_F2, u_At (At = top form of A as kinase of B) and species
  XA (free A form, position a), KA (K:A, p), FA (F1:A, q; row u_A + q d1), XB (free B form, (x, x')),
  KB (K:B, (c, c')), AB (At:B, (c, c')), FB (F2:B, (c, c')).
Coefficient of a monomial = Cauchy-Binet sum over own/carrier columns (factor W per carried complex), as casc_univ_se.
Usage: python3 ks_univ.py out.pkl"""
import sys, itertools, pickle, time
import numpy as np, symengine as se
W = se.Symbol("W"); kap = se.Symbol("k0")
E = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
th, d1, d2, uA, uB = E
add = lambda *vs: [sum(c) for c in zip(*vs)]
sc = lambda s, v: [s * x for x in v]
zK, zF1, zF2 = th, add(th, sc(-1, d1)), add(th, sc(-1, d2))
zAt = add(sc(-1, th), sc(kap, d1), uA)
dK, dA = d2, add(zAt, sc(-1, zF2))
ENZ = ["K", "F1", "F2", "At"]
LAW = {"K": [1, 0, 0, 0, 0], "F1": [0, 1, 0, 0, 0], "F2": [0, 0, 1, 0, 0], "At": [0, 0, 0, 1, 0],
       "XA": [0, 0, 0, 1, 0], "KA": [1, 0, 0, 1, 0], "FA": [0, 1, 0, 1, 0],
       "XB": [0, 0, 0, 0, 1], "KB": [1, 0, 0, 0, 1], "AB": [0, 0, 0, 1, 1], "FB": [0, 0, 1, 0, 1]}
CARRIER = {"KA": "K", "KB": "K", "FA": "F1", "FB": "F2", "AB": "At"}
TYPES = ["XA", "KA", "FA", "XB", "KB", "AB", "FB"]
def row(kind, lab):
    if kind == "K": return zK
    if kind == "F1": return zF1
    if kind == "F2": return zF2
    if kind == "At": return zAt
    if kind in ("XA", "KA", "FA"):
        s = se.Symbol({"XA": "a", "KA": "p", "FA": "q"}[kind] + f"_{lab}")
        if kind == "XA": return add(sc(-1, zK), uA, sc(s, d1))
        return add(uA, sc(s, d1))
    x = se.Symbol({"XB": "x", "KB": "c", "AB": "r", "FB": "s"}[kind] + f"_{lab}"); xp = se.Symbol({"XB": "x", "KB": "c", "AB": "r", "FB": "s"}[kind] + f"p_{lab}")
    pos = add(sc(x, dK), sc(xp, dA))
    if kind == "XB": return add(sc(-1, zK), uB, pos)
    base = {"KB": zK, "AB": zAt, "FB": zF2}[kind]
    return add(base, sc(-1, zK), uB, pos)
def det_df(M):
    n = len(M); memo = {}
    def rec(r, mask):
        if r == n: return se.Integer(1)
        if (r, mask) in memo: return memo[(r, mask)]
        tot = se.Integer(0)
        for c in range(n):
            if mask >> c & 1 and M[r][c] != 0:
                k = bin(mask & ((1 << c) - 1)).count("1"); tot += (-1) ** k * M[r][c] * rec(r + 1, mask & ~(1 << c))
        memo[(r, mask)] = se.expand(tot); return memo[(r, mask)]
    return rec(0, (1 << n) - 1)
def coefficient(mono):
    """mono: tuple of ('u', enzyme) or (kind, label); a repeated (kind, label) is a squared variable."""
    def cols(v):
        if v[0] == "u": return [(("E", v[1]), 0)]
        out = [(v, 0)]
        if v[0] in CARRIER: out.append((("E", CARRIER[v[0]]), 1))
        return out
    seen = set(); tot = se.Integer(0)
    for ch in itertools.product(*[cols(v) for v in mono]):
        cs = [c for c, _ in ch]
        if len(set(cs)) < len(cs): continue
        key = tuple(sorted(zip(map(str, cs), map(str, mono))))
        if key in seen: continue
        seen.add(key)
        Lm = np.array([LAW[c[1]] if c[0] == "E" else LAW[c[0]] for c in cs], dtype=float)
        dl = int(round(np.linalg.det(Lm)))
        if dl == 0: continue
        dr = det_df([row(c[1], None) if c[0] == "E" else row(c[0], c[1]) for c in cs])
        tot += dl * dr * W ** sum(k for _, k in ch)
    return se.expand(tot)
def patterns():
    items = [("u", e) for e in ENZ] + TYPES
    for combo in itertools.combinations_with_replacement(range(len(items)), 5):
        cnt = {}
        for i in combo: cnt[i] = cnt.get(i, 0) + 1
        per = []
        for i, k in cnt.items():
            it = items[i]
            if isinstance(it, tuple) or it in ("XA", "XB"):
                if k > 1: break
                per.append([[it if isinstance(it, tuple) else (it, 1)]])
            else:
                opts = []
                for part in ([(1,) * k] + ([(2,) + (1,) * (k - 2)] if k >= 2 else []) + ([(2, 2) + (1,) * (k - 4)] if k >= 4 else [])):
                    m = []
                    for lab, mult in enumerate(part, 1): m += [(it, lab)] * mult
                    opts.append(m)
                per.append(opts)
        else:
            for choice in itertools.product(*per):
                yield tuple(v for part in choice for v in part)
if __name__ == "__main__":
    out = sys.argv[1]; t0 = time.time(); res = []
    pats = list(dict.fromkeys(patterns()))
    for m in pats:
        c = coefficient(m)
        if c != 0: res.append((m, str(c)))
    print(f"{len(pats)} patterns, {len(res)} nonzero universal formulas ({time.time()-t0:.0f}s)")
    pickle.dump(res, open(out, "wb"))
