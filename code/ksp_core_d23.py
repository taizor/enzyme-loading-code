"""(C2), (C3), the hypotheses of Lemma 122 and the crude (E_K)/(E_P)/(C1) tests for the symbolic kind-d core tails
(non-C0 letter on tier j+1, alternating word on tiers j+2..L-1; ksp_core_symd.py) -- exact coefficient tests (flint).
Same tests as ksp_core_c23.py, with
 m = n_{j+1} = 1 + N1, n2 = 1 + N2, n3 = 1 + N3 (first tiers of the alternating word), c = n_L = 1 + C, a = n_j = 1 + A,
 K2 (word with >= 2 tiers): P2 = (n2+1)(n3+1)(1+M), the four similarities of Lemma 123;  K1 (one tier, j = L-3): P2 = n2 + 1,
 the two exact similarities (-(n2+1), 0, -n2), (-(n2+1), -n2, 0);   P = (m+1) P2 (product over tiers j+1..L-1),
 theta_{j+1} in [0, (n2+1)/(W-n2+1)], rho_{j+1} >= (W-n2+1)(W-n3+1) (K2) or = W-n2+1 (K1).
Usage: ksp_core_d23.py MODE(gen|j1n1|j1n2) WORD(K2|K1) TEST(c23|hyp|E) [i m]   (chunk i of m)"""
import sys, random, os
_a = sys.argv[:]
import flint
import ksp_core_symd_fl as CF
MODE, WORD, TEST = _a[1], _a[2], _a[3]; CH = (int(_a[4]), int(_a[5])) if len(_a) > 5 else (0, 1)
C2 = flint.fmpz_mpoly_ctx.get(("A", "N1", "N2", "N3", "C", "M", "w"), "lex"); A_, N1, N2, N3, C_, M_, w = C2.gens()
C1 = flint.fmpz_mpoly_ctx.get(("a", "c", "W", "m", "G", "V1", "V2"), "lex")
mm, n2, n3, av, cv = 1 + N1, 1 + N2, 1 + N3, 1 + A_, 1 + C_
P2 = (n2 + 1) * (n3 + 1) * (1 + M_) if WORD == "K2" else n2 + 1
P = (mm + 1) * P2
if MODE == "gen": Wd = 4 * (cv + 1) * P * av - 1 + w; PIB = None
elif MODE == "j1n1": Wd = P * av * (3 * cv + 4) - 1 + w; PIB = 2
elif MODE == "j1n2": Wd = P * av * (4 * cv + 6) - 1 + w; PIB = 3
QQ = (cv + 1) * P * av
QQ2 = cv * (av + 1) * P          # Lemma 127: W + 1 >= n_L X_{L-1} >= c (a+1) P X'
XB2 = bool(os.environ.get('XB2'))
if WORD == "K2":
    plo = n2 * (n3 + 1) * (1 + M_); phi = P2 - 1 - n3 * (1 + M_); SIMS = []
    for sg in (1, -1):
        for p_ in (plo, phi):
            q_ = P2 - 1 - p_; SIMS += [(sg * P2, sg * p_, -sg * q_), (sg * P2, -sg * q_, sg * p_)]
    RBm = (Wd - n2 + 1) * (Wd - n3 + 1)
else:
    SIMS = [(-(n2 + 1), 0 * N2, -n2), (-(n2 + 1), -n2, 0 * N2)]; RBm = Wd - n2 + 1
Dn = Wd - n2 + 1; THn = n2 + 1      # theta_{j+1} <= THn / Dn
ZERO = C2.from_dict({}); KEYS = ((0, 0), (1, 0), (0, 1), (1, 1))
def parts(e):
    """exponent dict in (a, c, W, m, G, V1, V2, T1, R1) -> {(dT1, dR1): fmpz_mpoly in (a, c, W, m, G, V1, V2)}"""
    out = {}
    for mo, k in e.items():
        d = out.setdefault((mo[7], mo[8]), {}); d[mo[:7]] = k
    return {k: C1.from_dict(d) for k, d in out.items()}
def comp(pt, sim): return {k: p.compose(av, cv, Wd, mm, sim[0], sim[1], sim[2], ctx=C2) for k, p in pt.items()}
def pos(q): return q.is_zero() or all(v >= 0 for v in q.coeffs())
def ok(e):
    """f(T, R) = e00 + e01 T + eR0 R + eR1 T R >= 0 for T in [0, THn/Dn], R >= RBm.  Fast path: if e00 >= 0 and
    Dn e00 + THn e01 >= 0 coefficientwise, the products with RBm are not needed."""
    e00, e01, eR0, eR1 = e[(0, 0)], e[(1, 0)], e[(0, 1)], e[(1, 1)]
    if not pos(eR0): return False
    r1 = Dn * eR0 + THn * eR1
    if not pos(r1): return False
    c0 = Dn * e00 + THn * e01
    if pos(e00) and pos(c0): return True
    for lo in (1, Dn, RBm):            # R >= RBm >= Dn >= 1 (eR0 >= 0 and r1 >= 0 already)
        if pos(e00 + eR0 * lo) and pos(c0 + r1 * lo): STAT[str(lo)[:6]] = STAT.get(str(lo)[:6], 0) + 1; return True
    return False
STAT = {}
def cond(t, lead, i1, i2):
    pl, p1, p2 = parts(t[lead]), parts(t[i1]), parts(t[i2]); res = []
    for sim in SIMS:
        cl, c1, c2 = comp(pl, sim), comp(p1, sim), comp(p2, sim)
        for s1 in (1, -1):
            for s2 in (1, -1):
                if PIB is None: e = {k: Wd * QQ * cl.get(k, ZERO) - 2 * QQ * s1 * c1.get(k, ZERO) - 3 * (Wd + 1) * s2 * c2.get(k, ZERO) for k in KEYS}
                else: e = {k: Wd * cl.get(k, ZERO) - 2 * s1 * c1.get(k, ZERO) - 3 * PIB * s2 * c2.get(k, ZERO) for k in KEYS}
                res.append(ok(e))
    return res
def cond_hyp(t, lead, i2):
    pl, p2 = parts(t[lead]), parts(t[i2]); res = []
    for sim in SIMS:
        cl, c2 = comp(pl, sim), comp(p2, sim)
        for s2 in (0, 1, -1):
            if s2 == 0: e = {k: cl.get(k, ZERO) for k in KEYS}
            elif PIB is None: e = {k: (QQ - 2) * cl.get(k, ZERO) - 2 * s2 * c2.get(k, ZERO) for k in KEYS}
            else: e = {k: (Wd - 2 * PIB + 1) * cl.get(k, ZERO) - (2 * PIB - 1) * s2 * c2.get(k, ZERO) for k in KEYS}
            res.append(ok(e))
    return res
def cond_E(t, row):
    idx = {"K": (3, 4, 5), "P": (3, 5, 4), "U": None}[row]
    pf, pu1, pu2 = parts(t[0]), parts(t[1]), parts(t[2])
    pc, pk1, pk2 = (parts(t[idx[0]]), parts(t[idx[1]]), parts(t[idx[2]])) if idx else ({}, {}, {})
    res = []
    S0 = (1, -1) if pc else (1,); S2 = (1, -1) if pk2 else (1,); S3 = (1, -1) if pu1 else (1,); S4 = (1, -1) if pu2 else (1,)
    for sim in SIMS:
        cf, cu1, cu2, cc, ck1, ck2 = (comp(x, sim) for x in (pf, pu1, pu2, pc, pk1, pk2))
        for s0 in S0:
            for s2 in S2:
                for s3 in S3:
                    for s4 in S4:
                        e = {}; e2 = {}
                        for k in KEYS:
                            g = lambda d: d.get(k, ZERO)
                            if PIB is None: e[k] = QQ * (g(cf) - s0 * g(cc)) + (Wd + 1) * ((QQ - 2) * g(ck1) - 2 * s2 * g(ck2) - s3 * g(cu1) - s4 * g(cu2))
                            if PIB is None and row == 'U' and XB2: e2[k] = QQ2 * g(cf) - (Wd + 1) * (s3 * g(cu1) + s4 * g(cu2))
                            else: e[k] = g(cf) - s0 * g(cc) + (Wd - 2 * PIB + 1) * g(ck1) - (2 * PIB - 1) * s2 * g(ck2) - PIB * (s3 * g(cu1) + s4 * g(cu2))
                        res.append(ok(e) or (bool(e2) and ok(e2)))
    return res
def dedupe(lst, sl):
    seen = set(); out = []
    for x in lst:
        key = tuple(x[2][i] for i in sl)
        if key not in seen: seen.add(key); out.append(x)
    return out
if __name__ == "__main__":
    R = CF.rows(); print(R["count"], "kind-d tails; mode", MODE, WORD, TEST, "chunk", CH, flush=True)
    if TEST in ("c23", "hyp"): jobs = [("K row", R["K"], (1, 0, 2)), ("P row", R["P"], (2, 0, 1))]
    elif TEST == "C1": jobs = [("C1 all", R["UA"], "U")]
    else: jobs = [("E_K", R["EK"], "K"), ("E_P", R["EP"], "P"), ("C1", R["U"], "U")]
    ONLY = os.environ.get("ONLY")
    for name, lst, arg in jobs:
        if ONLY and ONLY != name: continue
        if os.environ.get('G12'): lst = [x for x in lst if x[0][2] not in ('X:00/01', 'X:01/00', 'C1:00/01', 'C1:01/00', 'FC:00/01', 'FC:01/00')]
        smp = lst[CH[0]::CH[1]]; good = allc = 0; badt = []
        for lab, ri, t in smp:
            if TEST == "c23": r = cond(t, *arg)
            elif TEST == "hyp": r = cond_hyp(t, arg[0], arg[2])
            else: r = cond_E(t, arg)
            allc += len(r); good += sum(r)
            if not all(r): badt.append((lab, ri, r.count(False), len(r)))
        print(f"{TEST} {name}: {len(smp)} of {len(lst)} distinct, {allc} cases: pass {good}; failing tails {len(badt)}; first: {badt[:4]}", flush=True)
