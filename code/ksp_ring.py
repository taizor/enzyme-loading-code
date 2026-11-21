"""Ring coordinates and a 20-state transfer for K and P on every tier (KS_PH = P,..,P; kinase lists kin[t] = [T_{t-1}, K],
kin[0] = [K]).  Laws: K, P, U_t.  Rows: zK, zP, P_t (top form of tier t < L), Q (= e_{U_L}).
form(t, y) = P_t + sum_r (y_r - kappa_{t,r})(z_{kin r} - zP)  (t < L);   Q - z_{kin 0} + sum_r y_r (z_{kin r} - zP)  (t = L).
Transfer: the cut after tier t shares laws {K, P, U_t} and rows {zK, zP, P_t}; a state records which of them the left part
covers: (kL, pL, uL, zk, zp, pt) with kL + pL + uL = zk + zp + pt -> 20 states.  Global order: locals by tier, then K, P
(laws) and zK, zP (rows).  u_K, u_P belong to tier 0.  Usage: ksp_ring.py formulas.pkl [stride]"""
import sys, pickle, re, random, itertools, collections
import numpy as np
def setup(d):
    T = d["T"]; L = T - 1; kin = d["kin"]
    laws = ["K", "P"] + [f"U{t}" for t in range(T)]
    rows = ["zK", "zP"] + [f"P{t}" for t in range(L)] + ["Q"]
    return dict(T=T, L=L, kin=kin, laws=laws, rows=rows)
def zk(k): return "zK" if k == "K" else f"P{k[1:]}"
def lk(k): return "K" if k == "K" else f"U{k[1:]}"
def vecs(G, v, val):
    T, L, kin = G["T"], G["L"], G["kin"]
    if v[0] == "u":
        e = v[1]
        if e == "K": return [({"K": 1}, {"zK": 1}, 0)]
        if e == "P": return [({"P": 1}, {"zP": 1}, 0)]
        return [({f"U{e[1:]}": 1}, {f"P{e[1:]}": 1}, 0)]
    kind, t, lab = v[0], v[1], v[-1]; m = len(kin[t])
    base = {"X": f"x{t}_{lab}", "C": f"c{v[2]}{t}_{lab}" if kind == "C" else None, "FC": f"f{t}_{lab}"}[kind]
    y = [val(f"{base}_{j}") for j in range(m)]
    row = collections.defaultdict(float)
    if t < L:
        row[f"P{t}"] += 1
        for r in range(m):
            dv = y[r] - val(f"k{t}_{r}"); row[zk(kin[t][r])] += dv; row["zP"] -= dv
    else:
        row["Q"] += 1; row[zk(kin[t][0])] -= 1
        for r in range(m): row[zk(kin[t][r])] += y[r]; row["zP"] -= y[r]
    if kind == "X": return [({f"U{t}": 1}, dict(row), 0)]
    if kind == "C":
        k = kin[t][v[2]]; r2 = dict(row); r2[zk(k)] = r2.get(zk(k), 0) + 1
        return [({f"U{t}": 1, lk(k): 1}, r2, 0), ({lk(k): 1}, {zk(k): 1}, 1)]
    r2 = dict(row); r2["zP"] = r2.get("zP", 0) + 1
    return [({f"U{t}": 1, "P": 1}, r2, 0), ({"P": 1}, {"zP": 1}, 1)]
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
STATES = [s for s in itertools.product((0, 1), repeat=6) if s[0] + s[1] + s[2] == s[3] + s[4] + s[5]]
def tier_of(v):
    if v[0] == "u": return 0 if v[1] in ("K", "P") else int(v[1][1:])
    return v[1]
def tier_coords(G, t, si, so):
    L = G["L"]; lw, rw = [], []
    if so[2]: lw.append(f"U{t}")
    if so[5]: rw.append(f"P{t}" if t < L else "Q")
    if t > 0 and not si[2]: lw.append(f"U{t-1}")
    if t > 0 and not si[5]: rw.append(f"P{t-1}")
    for g, (a, b) in (("K", (0, 3)), ("P", (1, 4))):
        if so[a] and not si[a]: lw.append(g)
        if so[b] and not si[b]: rw.append("z" + g)
    return lw, rw
def transfer(G, pat, val, Wv):
    T, L = G["T"], G["L"]; lo, ro = G["laws"], G["rows"]
    tv = collections.defaultdict(list)
    for v in pat: tv[tier_of(v)].append(v)
    init = (0, 0, 1, 0, 0, 1); final = (1, 1, 1, 1, 1, 1)
    vec = {init: 1.0}
    for t in range(T):
        nxt = collections.defaultdict(float); outs = [final] if t == L else STATES
        for si, x in vec.items():
            for so in outs:
                if any(si[a] and not so[a] for a in (0, 1, 3, 4)): continue      # globals stay covered
                lw, rw = tier_coords(G, t, si, so)
                if len(lw) != len(tv[t]) or len(rw) != len(tv[t]): continue
                lw = sorted(lw, key=lo.index); rw = sorted(rw, key=ro.index)
                mval = colsum(G, tv[t], val, Wv, lw, rw) if tv[t] else 1.0
                if mval == 0: continue
                # sign: inversions between the columns used by tiers < t and this tier's columns, in the global order
                prevL = [c for c in lo if (c[0] == "U" and int(c[1:]) < t - 1) or (c == f"U{t-1}" and si[2]) or (c == "K" and si[0]) or (c == "P" and si[1])]
                prevR = [c for c in ro if (c[0] == "P" and c[1:].isdigit() and int(c[1:]) < t - 1) or (c == f"P{t-1}" and si[5]) or (c == "zK" and si[3]) or (c == "zP" and si[4])]
                eL = sum(1 for a in prevL for b in lw if lo.index(a) > lo.index(b))
                eR = sum(1 for a in prevR for b in rw if ro.index(a) > ro.index(b))
                nxt[so] += x * (-1) ** (eL + eR) * mval
        vec = nxt
    return vec.get(final, 0.0)
if __name__ == "__main__":
    d = pickle.load(open(sys.argv[1], "rb")); G = setup(d); F = d["formulas"]; stride = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    random.seed(1); badcb = badtr = n = 0
    for i, (pat, f) in enumerate(F):
        if i % stride: continue
        vals = {}
        def val(s):
            if s not in vals: vals[s] = random.uniform(-2, 2)
            return vals[s]
        Wv = 1.517; vals["W"] = Wv
        for s in set(re.findall(r"[A-Za-z]\w*", f)): val(s)
        fv = eval(f, {}, dict(vals)); n += 1
        c = colsum(G, list(pat), val, Wv, G["laws"], G["rows"])
        if abs(c - fv) > 1e-7 * max(1, abs(fv)): badcb += 1
        tr = transfer(G, pat, val, Wv)
        if abs(tr - fv) > 1e-7 * max(1, abs(fv)):
            badtr += 1
            if badtr <= 3: print("TRANSFER MISMATCH", pat, tr, fv)
    print(f"{sys.argv[1]}: {n} formulas; CB in ring coordinates mismatches {badcb}; transfer mismatches {badtr}")
