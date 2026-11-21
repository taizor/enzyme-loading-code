"""(C1) with the SIDED bounds for the core tails (kinds a, b, c) that lack a K or a P row, at j = 1 and j = 2 (explicit prefixes),
and with the crude bound h <= X'(|u1|+|u2|) for j >= 3 (X' >= X_2 >= 10, W + 1 >= Q X', Q = (c+1) P a).  Exact (flint).
 j = 1: X' = n0 + 1, Z' = n0, t = 0 (even); W + 1 >= P a ((n0+2)(c+1) + n0)        (Q_1 >= 0)
 j = 2: X' = (b0+1)(n0+1) + b0, Z' = (b0+1) n0, t = 1 (odd); W + 1 >= Q X'      (Corollary 116), b0 = n_1
Sided bounds for d = -t_U (M = max|d|, m = min|d|): mixed (incl. axis): big X'M + Z'm, small X'M + Z'm - (M - m);
 same sign: big X'M, small (X'-1)M; big side (mixed) = positive component larger XOR t odd; same sign: d >= 0 XOR t odd.
Signs of u1, u2 and of |u1| - |u2| are decided by the coefficient test on the domain (theta, rhobar handled as in Prop 124);
 when undecided, the unsided bound X'M + Z'm is used with both choices of which component is M.
Usage: ksp_core_c1.py mode(j1|j2|g3) [i m]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "build"]
import sympy as sp, flint
import ksp_core_sym as CS
SY = (CS.a, CS.c, CS.W, CS.G, CS.V1, CS.V2, CS.TH, CS.RB)
CTX = (flint.fmpq_mpoly_ctx if __import__("os").environ.get("QQ") else flint.fmpz_mpoly_ctx).get(("A", "N1", "N2", "N3", "C", "M", "N0", "B0", "S0", "S1", "w"), "lex"); A_, N1, N2, N3, C_, M_, N0, B0, S0, S1, w = CTX.gens()
C1x = (flint.fmpq_mpoly_ctx if __import__("os").environ.get("QQ") else flint.fmpz_mpoly_ctx).get(("a", "c", "W", "G", "V1", "V2"), "lex")
MODE = _a[1]; CH = (int(_a[2]), int(_a[3])) if len(_a) > 3 else (0, 1)
import os; FAM = os.environ.get('FAM', 'k3')   # k2: suffix of exactly 2 tiers (exact similarity); k3: >= 3 tiers
n1, n2, n3, av, cv = 1 + N1, 1 + N2, 1 + N3, 1 + A_, 1 + C_; P = (n1 + 1) * (n2 + 1) * ((n3 + 1) * (1 + M_) if FAM == 'k3' else 1); n0, b0 = 1 + N0, 1 + B0; Q = (cv + 1) * P * av
import os; LAST = os.environ.get("LAST")          # LAST=1: W + 1 >= n_L X_{L-1} >= c (a+1) P X'  (Lemma 127)
if MODE == "gen":      # general j >= 1: X' = 2 + 2Y + V0, Z' = 1 + V0, Pi_j = 2 + Y + V0 (X' + Z' = 2 Pi - 1, Z' <= Pi - 1);  JPAR = parity of j
    JODD = os.environ.get("JPAR", "odd") == "odd"; TODD = not JODD          # t = j - 1
    # prefix = first letter n0 + sub-path on tiers 1..j-1 with Pi0 = 1 + S0 + S1, Z0 = S0, X0 = 1 + S0 + 2 S1 (X0 + Z0 = 2 Pi0 - 1)
    PI0 = 1 + S0 + S1; XP = (n0 + 1) * PI0 + S0; ZP = n0 * PI0 + S1
    if os.environ.get("J1"): PI0 = 1 + 0 * S0; XP = n0 + 1; ZP = n0 + 0 * S0
    if os.environ.get("J3"):    # j >= 3: sub-path of >= 2 tiers: Pi0 = 4 + S0 + S1, Z0 = 2 + S0, X0 = 5 + S0 + 2 S1
        PI0 = 4 + S0 + S1; XP = (n0 + 1) * PI0 + 2 + S0; ZP = n0 * PI0 + 1 + S1
    if os.environ.get("PARAM") == "old":    # coarser (superset): X' = 2 + 2 S0 + S1, Z' = 1 + S1, Pi = 2 + S0 + S1;  n0 unknown (B0, BlastOdd unavailable)
        XP = 2 + 2 * S0 + S1; ZP = 1 + S1
    PI_ = (n0 + 1) * PI0 if os.environ.get("PARAM") != "old" else 2 + S0 + S1; DOM = os.environ.get("DOM", "Bj")
    if DOM == "Bj":      # Q_j:  W + 1 >= a P (X'(c+1) + Z' + c + 1 - c [j even]) (+ suffix sum for k2)
        Wd = av * P * (XP * (cv + 1) + ZP + cv + 1 - (0 if JODD else cv)) - 1 + w
        if FAM == "k2": Wd = Wd + n1 * (n2 + 1) + n2 * (cv + 1)
        else: Wd = Wd + (n1 * (n2 + 1) * (n3 + 1) + n2 * (n3 + 1) + n3) * (1 + M_)
    elif DOM == "B0":    # Q_0:  W + 1 >= n0 Pi0 (a+1) P (c+2)
        Wd = n0 * PI0 * (av + 1) * P * (cv + 2) - 1 + w
    elif DOM == "Blast": # Lemma 127:  W + 1 >= c X_{L-1} >= c ((a+1) P X' + a P [j odd])
        Wd = cv * ((av + 1) * P * XP + (av * P if JODD else 0)) - 1 + w
    elif DOM == "BlastEven":  # k2, j even => T = j + 4 even: W + 1 >= beta - 1 = c X_{L-1} + G + c - 1 (main last form), X_{L-1} = (a+1)P X' + n1(n2+1),
        assert FAM == "k2" and not JODD   #   G >= (a+1)(n1+1) Z' + a (n1+1)
        Wd = cv * ((av + 1) * P * XP + n1 * (n2 + 1)) + (av + 1) * (n1 + 1) * ZP + av * (n1 + 1) + cv - 1 - 1 + w + (1 if os.environ.get("DIAGB") else 0)
    elif DOM.startswith("Mix"):   # W + 1 >= lam B1 + (1 - lam) B2 <= max(B1, B2);  Mix:<B1>:<B2>:<num>:<den>  (needs QQ=1)
        _, b1, b2, nu, de = DOM.split(":"); lam = flint.fmpq(int(nu), int(de)); vals = {}
        for nm in (b1, b2):
            if nm == "Bj": v = av * P * (XP * (cv + 1) + ZP + cv + 1 - (0 if JODD else cv)) + (n1 * (n2 + 1) + n2 * (cv + 1) if FAM == "k2" else 0)
            elif nm == "BlastEven": v = cv * ((av + 1) * P * XP + n1 * (n2 + 1)) + (av + 1) * (n1 + 1) * ZP + av * (n1 + 1) + cv - 1
            elif nm == "Blast": v = cv * ((av + 1) * P * XP + (av * P if JODD else 0))
            elif nm == "B0": v = n0 * PI0 * (av + 1) * P * (cv + 2)
            vals[nm] = v
        Wd = lam * vals[b1] + (1 - lam) * vals[b2] - 1 + w
    elif DOM in ("K3odd", "K3even"):   # k3 family with parity of T: last form (odd T: beta_L; even T: beta - 1)
        assert FAM == "k3"; R_ = 1 + M_; TOD = DOM == "K3odd"
        jo, je = (1 if JODD else 0), (0 if JODD else 1)
        e_ = (XP - PI_) * (av + 1) * P + jo * av * P + je * n1 * (n2 + 1) * (n3 + 1) * R_ + jo * n2 * (n3 + 1) * R_ + je * n3 * R_
        if TOD:
            ev = (cv + 1) * (av + 1) * P * (ZP - n0 * PI0) + je * av * P * (cv + 1) + jo * n1 * (n2 + 1) * (n3 + 1) * R_ * (cv + 1) + je * n2 * (n3 + 1) * R_ * (cv + 1)
            Wd = n0 * PI0 * (av + 1) * P * (cv + 1) + cv * (2 * e_ + 1) + ev - 1 + w
        else:
            XL = PI_ * (av + 1) * P + e_            # X_{L-1} = Pi_{0..L-1} + e  (e here: the odd-s sum, lower bound)
            G_ = (av + 1) * (n1 + 1) * (n2 + 1) * ZP + je * av * (n1 + 1) * (n2 + 1) + jo * n1 * (n2 + 1)
            Wd = cv * XL + G_ + cv - 1 - 1 + w
    elif DOM == "BlastOdd":   # k2, j odd => T odd:  W + 1 >= beta_L = n0 P_1 + c (2e + 1) + n1 (n2+1)(c+1) + (prefix even terms >= 0)
        assert FAM == "k2" and JODD
        e_ = (XP - PI_) * (av + 1) * P + av * P + n2
        Wd = cv * (2 * e_ + 1) + n0 * PI0 * (av + 1) * P * (cv + 1) + n1 * (n2 + 1) * (cv + 1) + (cv + 1) * (av + 1) * P * (ZP - n0 * PI0) - 1 + w   # prefix even tiers j' in [2, j-1]: sum = Z' - n0 Pi0
    elif DOM == "Bj1":   # Q_{j+1}:  W + 1 >= n1 P1 (2 Pi_{j+1}(c+1) - c_{j+1} c),  P1 = P/(n1+1), Pi_{j+1} = (a+1) Pi, c_{j+1} = (a+1) Z' + a [j even] + [j odd]
        P1 = (n2 + 1) * ((n3 + 1) * (1 + M_) if FAM == "k3" else 1); cj1 = (av + 1) * ZP + (0 if JODD else av) + (1 if JODD else 0)
        Wd = n1 * P1 * (2 * (av + 1) * PI_ * (cv + 1) - cj1 * cv) - 1 + w
elif MODE == "j1k2":    # T = 5, j = 1, suffix tiers 2, 3: W + 1 >= beta_4 (last odd form; beta_4 >= delta_4)
    assert FAM == "k2"
    m0, m1, m2, m3, m4 = n0, av, n1, n2, cv
    beta4 = (m0*m1*m2*m3*m4 + m0*m1*m2*m3 + m0*m1*m2*m4 + m0*m1*m2 + m0*m1*m3*m4 + m0*m1*m3 + m0*m1*m4 + m0*m1 + m0*m2*m3*m4 + m0*m2*m3
             + m0*m2*m4 + m0*m2 + m0*m3*m4 + m0*m3 + m0*m4 + m0 + 2*m1*m2*m3*m4 + 2*m1*m2*m4 + 2*m1*m3*m4 + 2*m1*m4 + m2*m3*m4 + m2*m3 + m2*m4 + m2 + 2*m3*m4 + m4)
    XP, ZP, TODD = n0 + 1, n0, False; Wd = beta4 - 1 + w
    FORM = int(os.environ.get("FORM", "4"))
    if FORM != 4:     # W + 1 >= beta_i for a form with beta_i >= delta_i (checked coefficientwise below)
        sys.argv = ["x", "4", "1"]
        from ksp_rule import all_forms
        sv = sp.symbols("q0:5"); b_, d_ = all_forms(list(sv))[FORM]
        assert all(c >= 0 for c in sp.Poly(sp.expand(b_ - d_), *sv).coeffs()), "beta < delta somewhere"
        Px = sp.Poly(sp.expand(b_), *sv); cx = flint.fmpz_mpoly_ctx.get(("q0", "q1", "q2", "q3", "q4"), "lex")
        bf = cx.from_dict({tuple(int(v) for v in m): int(c) for m, c in Px.terms()})
        Wd = bf.compose(m0, m1, m2, m3, m4, ctx=CTX) - 1 + w
elif MODE == "j1": XP, ZP, TODD = n0 + 1, n0, False; Wd = (cv * (av + 1) * P * (n0 + 1) if LAST else P * av * ((n0 + 2) * (cv + 1) + n0)) - 1 + w
elif MODE == "j2": XP, ZP, TODD = (b0 + 1) * (n0 + 1) + b0, (b0 + 1) * n0, True; Wd = ((cv * (av + 1) * P) if LAST else Q) * ((b0 + 1) * (n0 + 1) + b0) - 1 + w
else: XP = ZP = None; TODD = None; Wd = 10 * Q - 1 + w
SIMS = []
if FAM == "k2":      # G = +P, first-fed component n1 (n2+1), other n2   (Lemma 123, exact for two tiers)
    p_, q_ = n1 * (n2 + 1), n2 + 0 * w; SIMS = [(P, p_, -q_), (P, -q_, p_)]
else:                # >= 3 tiers: p = n1 (n2+1)(n3+1)(1+M) + n3 (1+M) + r, q = n2 (n3+1)(1+M) + (M - r), 0 <= r <= M: end points
    base = n1 * (n2 + 1) * (n3 + 1) * (1 + M_) + n3 * (1 + M_)
    _tp = os.environ.get("TPAR"); _jp = os.environ.get("JPAR", "odd")
    SGS = (1, -1) if not _tp else ((1,) if (_tp == "odd") == (_jp == "odd") else (-1,))     # sigma = (-1)^k, k = T - 2 - j
    for sg in SGS:
        for p_ in (base, base + M_):
            q_ = P - 1 - p_; SIMS += [(sg * P, sg * p_, -sg * q_), (sg * P, -sg * q_, sg * p_)]
Dn = Wd - n1 + 1; RBm = (Wd - n1 + 1) * (Wd - n2 + 1); ZERO = CTX.from_dict({}); KEYS = ((0, 0), (1, 0), (0, 1), (1, 1))
def parts(e):
    out = {}
    if e == 0: return out
    for m, k in sp.Poly(e, *SY).terms():
        d = out.setdefault((int(m[6]), int(m[7])), {}); d[tuple(int(v) for v in m[:6])] = int(k)
    return {k: C1x.from_dict(d) for k, d in out.items()}
def comp(pt, sim): return {k: p.compose(av, cv, Wd, sim[0], sim[1], sim[2], ctx=CTX) for k, p in pt.items()}
def pos(q): return q.is_zero() or min(q.coeffs()) >= 0
def nonneg(e):      # e: dict over (dTH, dRB) of polys; >= 0 for theta in [0, (n1+1)/(W-n1+1)], rhobar >= RBm   (lazy, with shortcuts)
    e00, e01, eR0, eR1 = (e.get(k, ZERO) for k in KEYS)
    if not pos(eR0): return False
    if not (pos(e00) or pos(e00 + eR0 * RBm)): return False
    T3 = Dn * eR0 + (n1 + 1) * eR1
    if not pos(T3): return False
    A4 = Dn * e00 + (n1 + 1) * e01
    return pos(A4) or pos(A4 + T3 * RBm)
def lin(*terms):    # linear combination of dicts with poly coefficients
    out = {}
    for c, d in terms:
        for k, v in d.items(): out[k] = out.get(k, ZERO) + c * v
    return out
def sgn(d):
    if all(v.is_zero() for v in d.values()): return 0
    if nonneg(d): return 1
    if nonneg(lin((-1, d))): return -1
    return None
def sided(d1, d2, g1, g2):
    """sided bound(s) for h(d) given the signs g1, g2 of d1, d2 (0 allowed); [] if the order of |d1|, |d2| cannot be decided"""
    if g1 == 0 and g2 == 0: return [lin()]
    if g1 * g2 <= 0:                        # mixed or axis
        if g1 >= 0 and g2 <= 0: pcomp, ncomp = d1, lin((-1, d2))
        else: pcomp, ncomp = d2, lin((-1, d1))
        cmpd = sgn(lin((1, pcomp), (-1, ncomp)))
        if cmpd is None:                     # both orders: big-side form with either component as M (valid bound X'M + Z'm >= h)
            out = []                     # both orders, each with the bound of its own side (each valid where that order holds)
            for Mx, mn, poslarger in ((pcomp, ncomp, True), (ncomp, pcomp, False)):
                big = poslarger != TODD
                out.append(lin((XP, Mx), (ZP, mn)) if big else lin((XP - 1, Mx), (ZP + 1, mn)))
            return out
        Mx, mn = (pcomp, ncomp) if cmpd >= 0 else (ncomp, pcomp)
        big = (cmpd >= 0) != TODD
        return [lin((XP, Mx), (ZP, mn)) if big else lin((XP - 1, Mx), (ZP + 1, mn))]
    plus = g1 > 0; big = plus != TODD
    a1, a2 = (d1, d2) if plus else (lin((-1, d1)), lin((-1, d2)))
    c12 = sgn(lin((1, a1), (-1, a2))); k_ = XP if big else XP - 1
    if c12 is None: return [lin((k_, a1)), lin((k_, a2))] if False else [lin((k_, a1), (k_, a2))]
    return [lin((k_, a1 if c12 >= 0 else a2))]
def check(t):
    pf, pu1, pu2 = parts(t[0]), parts(t[1]), parts(t[2]); res = []; undec = 0
    for sim in SIMS:
        f, u1, u2 = comp(pf, sim), comp(pu1, sim), comp(pu2, sim)
        if MODE == "g3":     # crude: Q t_f - (W+1)(s1 u1 + s2 u2) >= 0, all signs
            res.append(all(nonneg(lin((Q, f), (-(Wd + 1) * s1, u1), (-(Wd + 1) * s2, u2))) for s1 in (1, -1) for s2 in (1, -1))); continue
        d1, d2 = lin((-1, u1)), lin((-1, u2)); g1, g2 = sgn(d1), sgn(d2)
        hyps = [(g1, g2)] if (g1 is not None and g2 is not None) else [(x, y) for x in ([g1] if g1 is not None else [1, -1]) for y in ([g2] if g2 is not None else [1, -1])]
        allc = []
        for (g1, g2) in hyps:      # each hypothesis: the bound is valid where it holds; the inequality is then tested on the whole domain
            cands = sided(d1, d2, g1, g2)
            if not cands:
                cands = [lin((XP * s1, d1), (ZP * s2, d2)) for s1 in (1, -1) for s2 in (1, -1)] + [lin((ZP * s1, d1), (XP * s2, d2)) for s1 in (1, -1) for s2 in (1, -1)]
            allc += cands
        if len(hyps) > 1: undec += 1
        cands = allc
        res.append(all(nonneg(lin((1, f), (-1, b))) for b in cands))
    return res, undec
if __name__ == "__main__":
    T_ = CS.tails(); seen = set(); lst = []
    for x in T_:
        t = x[2]
        cpl = any(e != 0 for e in t[3:6]) and any(e != 0 for e in t[6:9])
        if cpl != (os.environ.get('ROWS') == 'coupled'): continue     # ROWS=coupled: only tails with both a K and a P row
        if all(e == 0 for e in t[1:3]) : continue
        key = tuple(t[0:3])
        if key not in seen: seen.add(key); lst.append(x)
    if os.environ.get("ONLY"):
        import pickle as _pk; only = set(_pk.load(open(os.environ["ONLY"], "rb"))); lst = [x for x in lst if (str(x[0]), x[1]) in only]
    lst = lst[CH[0]::CH[1]]; good = allc = und = 0; bad = []; REC = {}
    print(f"mode {MODE}: {len(lst)} distinct U parts of tails lacking a K or a P row (chunk {CH})", flush=True)
    for lab, ri, t in lst:
        r, u = check(t); allc += len(r); good += sum(r); und += u; REC[(str(lab), ri)] = r
        if not all(r): bad.append((lab, ri, r.count(False)))
    print(f"mode {MODE}: {allc} cases (U part x similarity): pass {good}; undecided sides {und}; failing U parts {len(bad)}; first {bad[:5]}", flush=True)
    import pickle; pickle.dump(REC, open(f"{os.environ.get('OUT', 'out')}/c1rec_{MODE}_{FAM}_{os.environ.get('LAST', '0')}_{os.environ.get('FORM', '4')}_{os.environ.get('JPAR', '-')}{os.environ.get('TPAR', '')}_{os.environ.get('DOM', '-').replace(':', '-')}_{os.environ.get('PARAM', 'new')}{'J1' if os.environ.get('J1') else ''}{'J3' if os.environ.get('J3') else ''}_{CH[0]}_{CH[1]}{os.environ.get('TAG', '')}{'_cpl' if os.environ.get('ROWS') == 'coupled' else ''}.pkl", "wb"))
