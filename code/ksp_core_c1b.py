"""k3b: reduced-variable version of the k3 family of ksp_core_c1.py (suffix of >= 3 tiers), mode gen only.
Variables: A, N1, C, E, F, N0, S0, S1, w (9).  P'' = (n2+1)(n3+1)R = 4 + 2E + F (any integer >= 4), P = (n1+1) P'',
e1 = n3 R + r = 1 + E  (0 <= r <= R-1; n3 R <= e1 <= (n3+1) R - 1 <= P''/2 - 1  <=>  F >= 0),
p = n1 P'' + e1, q = P - 1 - p = P'' - 2 - E.   Superset of the k3 similarities (Lemma 123 at depth 3).
Domains (lower bounds for W+1, all weakened to P'' form):
 Bj:    a P (X'(c+1) + Z' + c + 1 - c[j even]) + n1 P'' + 1     (suffix sum >= n1 (n2+1)(n3+1) R + n3 R >= n1 P'' + 1)
 B0, Blast, Bj1 (P1 = P''): as in ksp_core_c1.py
 K3odd / K3even: terms with n2, n3 replaced by lower bounds  n2 (n3+1) R >= P''/2 >= 2 + E,  n3 R >= 1,  n2 + 1 >= 2.
rho-bar >= (W - n1 + 1)(W - P'' + 2)  (n2 <= P''/2 - 1).
Usage: DOM=... JPAR=... TPAR=... ksp_core_c1b.py gen i m"""
import sys, os
_a = sys.argv[:]; sys.argv = ["x", "build"]
import sympy as sp, flint
import ksp_core_sym as CS
SY = (CS.a, CS.c, CS.W, CS.G, CS.V1, CS.V2, CS.TH, CS.RB)
_K = flint.fmpq_mpoly_ctx if os.environ.get("QQ") else flint.fmpz_mpoly_ctx
CTX = _K.get(("A", "N1", "E", "F", "C", "N0", "S0", "S1", "w"), "lex"); A_, N1, E_, F_, C_, N0, S0, S1, w = CTX.gens()
C1x = _K.get(("a", "c", "W", "G", "V1", "V2"), "lex")
MODE = _a[1]; CH = (int(_a[2]), int(_a[3])) if len(_a) > 3 else (0, 1)
FAM = "k3b"
n1, av, cv, n0 = 1 + N1, 1 + A_, 1 + C_, 1 + N0
PPP = 4 + 2 * E_ + F_; e1 = 1 + E_; P = (n1 + 1) * PPP
assert MODE == "gen"
JODD = os.environ.get("JPAR", "odd") == "odd"; TODD = not JODD
PI0 = 1 + S0 + S1; XP = (n0 + 1) * PI0 + S0; ZP = n0 * PI0 + S1
if os.environ.get("J1"): PI0 = 1 + 0 * S0; XP = n0 + 1; ZP = n0 + 0 * S0
if os.environ.get("J3"): PI0 = 4 + S0 + S1; XP = (n0 + 1) * PI0 + 2 + S0; ZP = n0 * PI0 + 1 + S1
PI_ = (n0 + 1) * PI0; DOM = os.environ.get("DOM", "Bj")
jo, je = (1 if JODD else 0), (0 if JODD else 1)
p_ = n1 * PPP + e1; q_ = PPP - 2 - E_          # the similarity components (p + q = P - 1); used EXACTLY in X_{L-1} and beta_L
XL = XP * (av + 1) * P + jo * (av * P + q_) + je * p_      # X_{L-1} (identity, ksp_k3b_domcheck.py)
def dom(nm):
    if nm == "Bj":     # suffix sum of beta_j: sum_{j<i<=L-1} n_i (P_{i+1} if i = L-1 mod 2 else M_i) = (c+1) p + q  or  p + (c+1) q
        assert os.environ.get("TPAR") in ("odd", "even"); TOD_ = os.environ["TPAR"] == "odd"
        suf = (cv + 1) * p_ + q_ if JODD != TOD_ else p_ + (cv + 1) * q_
        return av * P * (XP * (cv + 1) + ZP + cv + 1 - (0 if JODD else cv)) + suf
    if nm == "B0": return n0 * PI0 * (av + 1) * P * (cv + 2)
    if nm == "Blast": return cv * XL                                                       # Lemma 127: W+1 >= n_L X_{L-1}
    if nm == "Bj1":
        cj1 = (av + 1) * ZP + (0 if JODD else av) + (1 if JODD else 0)
        return n1 * PPP * (2 * (av + 1) * PI_ * (cv + 1) - cj1 * cv)
    if nm == "K3odd": return cv * XL + ZP * (av + 1) * P + je * (av * P + q_) + jo * p_   # T odd: beta_L (identity)
    if nm == "K3even": return cv * XL + 2 * (av + 1) * (n1 + 1) * ZP + je * 2 * av * (n1 + 1) + jo * 2 * n1 + cv - 2   # T even: <= beta - 1
    if nm == "Free": return 0 * w     # diagnostics only: W = w - 1
    raise ValueError(nm)
if DOM.startswith("Mix"):
    _, b1, b2, nu, de = DOM.split(":"); lam = flint.fmpq(int(nu), int(de))
    Wd = lam * dom(b1) + (1 - lam) * dom(b2) - 1 + w
else: Wd = dom(DOM) - 1 + w
SIMS = []
_tp = os.environ.get("TPAR"); _jp = os.environ.get("JPAR", "odd")
SGS = (1, -1) if not _tp else ((1,) if (_tp == "odd") == (_jp == "odd") else (-1,))
for sg in SGS: SIMS += [(sg * P, sg * p_, -sg * q_), (sg * P, -sg * q_, sg * p_)]
Dn = Wd - n1 + 1; RBm = (Wd - n1 + 1) * (Wd - PPP + 2); ZERO = CTX.from_dict({}); KEYS = ((0, 0), (1, 0), (0, 1), (1, 1))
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
    if c12 is None: return [lin((k_, a1)), lin((k_, a2))]     # f >= k a1 and f >= k a2 on the whole domain <=> f >= k max(a1, a2)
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
    import pickle; pickle.dump(REC, open(f"{os.environ.get('OUT', 'out')}/c1rec_{MODE}_k3b_{os.environ.get('LAST', '0')}_{os.environ.get('FORM', '4')}_{os.environ.get('JPAR', '-')}{os.environ.get('TPAR', '')}_{os.environ.get('DOM', '-').replace(':', '-')}_{os.environ.get('PARAM', 'new')}{'J1' if os.environ.get('J1') else ''}{'J3' if os.environ.get('J3') else ''}_{CH[0]}_{CH[1]}{os.environ.get('TAG', '')}{'_cpl' if os.environ.get('ROWS') == 'coupled' else ''}.pkl", "wb"))
