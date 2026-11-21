"""(C2), (C3) for the symbolic core tails (kinds a, b, c) with the four similarities of Lemma 123 -- exact coefficient test (flint).
(C2): t_d1 - GAM |t_c| - THB |t_d2| >= 0 with GAM = 1/13, THB = 41/100 (Corollary 116; worst case), all four sign choices; (C3) mirror.
Domain: a = n_j = 1 + A, n1 = n_{j+1} = 1 + N1, n2 = n_{j+2} = 1 + N2, c = n_L = 1 + C, P = (n1+1)(n2+1)(1 + M),
 W = W0 - 1 + w with W0 = KW (c+1) P a  (Corollary 116 gives KW = 2 at least, since X_{j-1} >= 2),
 theta_j in [0, (n1+1)/(W-n1+1)] (linear: end points), rhobar_j >= (W-n1+1)(W-n2+1) (linear: coefficient and value at the bound).
Similarities: G = s P, V = (s p, -s q) or (-s q, s p), p + q = P - 1, p in {P n1/(n1+1), P - 1 - P n2/((n1+1)(n2+1))}, s = +-1.
Usage: ksp_core_c23.py [nsample] [KW]"""
import sys, random
_a = sys.argv[:]; sys.argv = ["x", "build"]
import sympy as sp, flint
import ksp_core_sym as CS
SY = (CS.a, CS.c, CS.W, CS.G, CS.V1, CS.V2, CS.TH, CS.RB)
C2 = flint.fmpz_mpoly_ctx.get(("A", "N1", "N2", "C", "M", "Y", "w"), "lex"); A_, N1, N2, C_, M_, Y_, w = C2.gens()
C1 = flint.fmpz_mpoly_ctx.get(("a", "c", "W", "G", "V1", "V2"), "lex")
n1, n2, av, cv = 1 + N1, 1 + N2, 1 + A_, 1 + C_; P = (n1 + 1) * (n2 + 1) * (1 + M_)
MODE = _a[2] if len(_a) > 2 else "gen"
# box of Lemma 93 with W + 1 >= 8 Pi_j:  GAM <= 2/W,  THB <= 3 Pi_j/W;  Pi_j <= X' = X_{j-1}
if MODE == "gen":      # X' >= 4:  W + 1 >= 4 (c+1) P a, and Pi_j <= X' <= (W+1)/((c+1) P a)  (Corollary 116), so THB <= 3 (W+1)/(W (c+1) P a)
    Wd = 4 * (cv + 1) * P * av - 1 + w; PIB = None
elif MODE == "j1n1":   # j = 1, n_0 = 1: Pi_1 = 2, Q_1 >= 0 gives W + 1 >= P a (3c + 4)
    Wd = P * av * (3 * cv + 4) - 1 + w; PIB = 2 + 0 * Y_
elif MODE == "j1n2":   # j = 1, n_0 = 2: Pi_1 = 3, W + 1 >= P a (4c + 6)
    Wd = P * av * (4 * cv + 6) - 1 + w; PIB = 3 + 0 * Y_
CH = (int(_a[3]), int(_a[4])) if len(_a) > 4 else (0, 1)   # chunk i of m
plo = n1 * (n2 + 1) * (1 + M_); phi = P - 1 - n2 * (1 + M_)
SIMS = []
for sg in (1, -1):
    for p_ in (plo, phi):
        q_ = P - 1 - p_; SIMS += [(sg * P, sg * p_, -sg * q_), (sg * P, -sg * q_, sg * p_)]
QQ = (cv + 1) * P * av
Dn = Wd - n1 + 1; RBm = (Wd - n1 + 1) * (Wd - n2 + 1)
def parts(e):
    """sympy poly -> {(dTH, dRB): fmpz_mpoly in (a, c, W, G, V1, V2)}"""
    out = {}
    if e == 0: return out
    for m, k in sp.Poly(e, *SY).terms():
        key = (int(m[6]), int(m[7])); d = out.setdefault(key, {}); d[tuple(int(v) for v in m[:6])] = int(k)
    return {k: C1.from_dict(d) for k, d in out.items()}
ZERO = C2.from_dict({})
def comp(pt, sim):
    return {k: p.compose(av, cv, Wd, sim[0], sim[1], sim[2], ctx=C2) for k, p in pt.items()}
def pos(q): return q.is_zero() or all(v >= 0 for v in q.coeffs())
def cond(t, lead, i1, i2):
    pl, p1, p2 = parts(t[lead]), parts(t[i1]), parts(t[i2]); res = []
    for sim in SIMS:
        cl, c1, c2 = comp(pl, sim), comp(p1, sim), comp(p2, sim)
        for s1 in (1, -1):
            for s2 in (1, -1):
                if PIB is None: e = {k: Wd * QQ * cl.get(k, ZERO) - 2 * QQ * s1 * c1.get(k, ZERO) - 3 * (Wd + 1) * s2 * c2.get(k, ZERO) for k in ((0, 0), (1, 0), (0, 1), (1, 1))}
                else: e = {k: Wd * cl.get(k, ZERO) - 2 * s1 * c1.get(k, ZERO) - 3 * PIB * s2 * c2.get(k, ZERO) for k in ((0, 0), (1, 0), (0, 1), (1, 1))}
                e00, e01, eR0, eR1 = e[(0, 0)], e[(1, 0)], e[(0, 1)], e[(1, 1)]
                tests = [eR0, e00 + eR0 * RBm, Dn * eR0 + (n1 + 1) * eR1, Dn * e00 + (n1 + 1) * e01 + (Dn * eR0 + (n1 + 1) * eR1) * RBm]
                res.append(all(pos(x) for x in tests))
    return res
def cond_hyp(t, lead, i2):
    """hypotheses of Lemma 122: lead >= 0 and E = lead (W - m - 1) - |t_i2| (m + 1) >= 0, m = 2 Pi_j - 2.
    gen: Pi <= (W+1)/Q, Q = (c+1) P a: it suffices that (Q - 2) lead - 2 |t_i2| >= 0.   j1n1: Pi = 2;  j1n2: Pi = 3."""
    pl, p2 = parts(t[lead]), parts(t[i2]); res = []
    for sim in SIMS:
        cl, c2 = comp(pl, sim), comp(p2, sim)
        for s2 in (0, 1, -1):          # 0: the test lead >= 0
            if s2 == 0: e = {k: cl.get(k, ZERO) for k in ((0, 0), (1, 0), (0, 1), (1, 1))}
            elif PIB is None: e = {k: (QQ - 2) * cl.get(k, ZERO) - 2 * s2 * c2.get(k, ZERO) for k in ((0, 0), (1, 0), (0, 1), (1, 1))}
            else: e = {k: (Wd - 2 * PIB + 1) * cl.get(k, ZERO) - (2 * PIB - 1) * s2 * c2.get(k, ZERO) for k in ((0, 0), (1, 0), (0, 1), (1, 1))}
            e00, e01, eR0, eR1 = e[(0, 0)], e[(1, 0)], e[(0, 1)], e[(1, 1)]
            tests = [eR0, e00 + eR0 * RBm, Dn * eR0 + (n1 + 1) * eR1, Dn * e00 + (n1 + 1) * e01 + (Dn * eR0 + (n1 + 1) * eR1) * RBm]
            res.append(all(pos(x) for x in tests))
    return res
def cond_E(t, row):
    """crude (E_K) / (E_P) / (C1):  h_{j-1}(v) <= X'(|v1| + |v2|).
    row = 'K': t_f - |t_c| + E_K - X'(|u1|+|u2|) >= 0, E_K = k1 (W - 2Pi + 1) - |k2| (2Pi - 1);  'P': mirror;  'U': t_f - X'(|u1|+|u2|) >= 0.
    gen: Pi <= X' <= (W+1)/Q:  Q (t_f - s0 t_c) + (W+1) [(Q-2) k1 - 2 s2 k2 - s3 u1 - s4 u2] >= 0.   j1n1: X' = Pi = 2.  j1n2: X' = Pi = 3."""
    idx = {"K": (3, 4, 5), "P": (6, 8, 7), "U": None}[row]
    pf, pu1, pu2 = parts(t[0]), parts(t[1]), parts(t[2])
    pc, pk1, pk2 = (parts(t[idx[0]]), parts(t[idx[1]]), parts(t[idx[2]])) if idx else ({}, {}, {})
    res = []; KEYS = ((0, 0), (1, 0), (0, 1), (1, 1))
    S0 = (1, -1) if pc else (1,); S2 = (1, -1) if pk2 else (1,); S3 = (1, -1) if pu1 else (1,); S4 = (1, -1) if pu2 else (1,)
    for sim in SIMS:
        cf, cu1, cu2, cc, ck1, ck2 = (comp(x, sim) for x in (pf, pu1, pu2, pc, pk1, pk2))
        for s0 in S0:
            for s2 in S2:
                for s3 in S3:
                    for s4 in S4:
                        e = {}
                        for k in KEYS:
                            g = lambda d: d.get(k, ZERO)
                            if PIB is None: e[k] = QQ * (g(cf) - s0 * g(cc)) + (Wd + 1) * ((QQ - 2) * g(ck1) - 2 * s2 * g(ck2) - s3 * g(cu1) - s4 * g(cu2))
                            else: e[k] = g(cf) - s0 * g(cc) + (Wd - 2 * PIB + 1) * g(ck1) - (2 * PIB - 1) * s2 * g(ck2) - PIB * (s3 * g(cu1) + s4 * g(cu2))
                        e00, e01, eR0, eR1 = e[(0, 0)], e[(1, 0)], e[(0, 1)], e[(1, 1)]
                        tests = [eR0, e00 + eR0 * RBm, Dn * eR0 + (n1 + 1) * eR1, Dn * e00 + (n1 + 1) * e01 + (Dn * eR0 + (n1 + 1) * eR1) * RBm]
                        res.append(all(pos(x) for x in tests))
    return res
def run_E(NS):
    import os; ROWS = os.environ.get("ROWS", "KPU")
    T_ = CS.tails(); random.seed(1)
    for row, sel, sl in (("K", lambda t: any(e != 0 for e in t[3:6]), (0, 1, 2, 3, 4, 5)), ("P", lambda t: any(e != 0 for e in t[6:9]), (0, 1, 2, 6, 7, 8)),
                         ("U", lambda t: not (any(e != 0 for e in t[3:6]) and any(e != 0 for e in t[6:9])), (0, 1, 2))):
        if row not in ROWS: continue
        seen = set(); lst = []
        for x in T_:
            if not sel(x[2]): continue
            key = tuple(x[2][i] for i in sl)
            if key not in seen: seen.add(key); lst.append(x)
        smp = random.sample(lst, min(NS, len(lst))) if NS else lst[CH[0]::CH[1]]; good = allc = 0; badt = []
        for lab, ri, t in smp:
            r = cond_E(t, row); allc += len(r); good += sum(r)
            if not all(r): badt.append((lab, ri, r.count(False), len(r)))
        print(f"crude ({'E_' + row if row != 'U' else 'C1'}) [{ {'K': 'tails with a K row', 'P': 'tails with a P row', 'U': 'tails lacking a K or a P row'}[row] }]: {len(smp)} of {len(lst)} distinct, {allc} cases: pass {good}; failing tails {len(badt)}; first: {badt[:4]}", flush=True)
HYP = len(_a) > 5 and _a[5] == "hyp"
if __name__ == "__main__" and len(_a) > 5 and _a[5] == "E":
    print("mode", MODE, flush=True); run_E(int(_a[1]) if len(_a) > 1 else 0)
elif __name__ == "__main__":
    T_ = CS.tails(); random.seed(1); NS = int(_a[1]) if len(_a) > 1 else 0
    K = [x for x in T_ if any(e != 0 for e in x[2][3:6])]; Pp = [x for x in T_ if any(e != 0 for e in x[2][6:9])]
    def dedupe(lst, sl):
        seen = set(); out = []
        for x in lst:
            key = tuple(x[2][sl])
            if key not in seen: seen.add(key); out.append(x)
        return out
    K, Pp = dedupe(K, slice(3, 6)), dedupe(Pp, slice(6, 9))
    print(len(T_), "tails;", len(K), "distinct K rows,", len(Pp), "distinct P rows; mode", MODE, "chunk", CH, flush=True)
    for name, lst, (lead, i1, i2) in (("(C2)", K, (4, 3, 5)), ("(C3)", Pp, (8, 6, 7))):
        smp = random.sample(lst, min(NS, len(lst))) if NS else lst[CH[0]::CH[1]]; good = 0; allc = 0; badt = []
        for lab, ri, t in smp:
            r = cond_hyp(t, lead, i2) if HYP else cond(t, lead, i1, i2); allc += len(r); good += sum(r)
            if not all(r): badt.append((lab, ri, r.count(False)))
        if HYP: name = "hypotheses of Lemma 122, " + ("K row" if lead == 4 else "P row")
        print(f"{name}: {len(smp)} tails, {allc} cases (similarity x signs): coefficient test passes {good}; failing tails {len(badt)}; first: {badt[:3]}", flush=True)
