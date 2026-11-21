"""(D) for core tails: t_f >= h^D_{j-1}(-t_U), via the axis reduction and the exact axis dead supports.
 d = -t_U, M = |d_i| >= m = |d_k|:   h^D(d) <= M h^D(s_i e_i) + m h^D(s_k e_k) <= M (X_t - T) + m X_t   (sublinearity; h^D <= h <= X_t on axes)
 axis dead supports (Lemma 119 on the axes, Lemma 77 for h):  h^D_t(big axis) = X_t - gamma_t, h^D_t(small axis) = X_t - eps_t,
   gamma_t = min_tau X_{tau-1} Pi_{tau+1..t},  eps_t = min_tau [X_{tau-1} Pi_{tau+1..t} + sum_{tau<s<=t} (-1)^{s+1} n_s Pi_{s+1..t}],  X_{-1} = 1.
 Since tau* (the argmin) is unknown, the test is run for EVERY tau, on the domain that adds the form Q_tau of the prefix tier tau:
   W + 1 >= beta_tau >= n_tau M_tau (2 Pi_tau (c+1) - c_tau c),  c_tau = Z_{tau-1} + [tau even],  M_tau = Pi_R (a+1) P.
 Prefix = left path (tiers 0..tau-1, length tau; empty: (Pi, X, Z) = (1, 1, 0)), letter b = n_tau = 1 + B, right path (tiers tau+1..t).
   Nonempty path of odd length: (2+2U+V, 2+3U+V, 1+U+V); even length: (4+2U+V, 5+3U+V, 2+U+V)  [Pi/2 <= Z <= Pi - 1; even: Z <= Pi - 2].   env CASE = <L><R><taupar>, L, R in {e, f}.
 Suffix (unified k2 + k3): P'' = 2 + 2E + F, p = n1 P'' + E, q = P'' - 1 - E  (k2: E = 0, P'' = n2 + 1).
Usage: CASE=ff0 JPAR=odd TPAR=odd DOM=Bj|K3|Btau|Mix:..  ksp_core_d.py gen i m"""
import sys, os
_a = sys.argv[:]; sys.argv = ["x", "build"]
import sympy as sp, flint
import ksp_core_sym as CS
SY = (CS.a, CS.c, CS.W, CS.G, CS.V1, CS.V2, CS.TH, CS.RB)
_K = flint.fmpq_mpoly_ctx if os.environ.get("QQ") else flint.fmpz_mpoly_ctx
CTX = _K.get(("A", "N1", "E", "F", "C", "B", "Hh", "Lw", "Kx", "S0", "S1", "R0", "R1", "w"), "lex"); A_, N1, E_, F_, C_, B_, Hh, Lw, Kx, S0, S1, R0, R1, w = CTX.gens()
C1x = _K.get(("a", "c", "W", "G", "V1", "V2"), "lex")
MODE = _a[1]; CH = (int(_a[2]), int(_a[3])) if len(_a) > 3 else (0, 1)
n1, av, cv = 1 + N1, 1 + A_, 1 + C_
PPP = 2 + 2 * E_ + F_; P = (n1 + 1) * PPP; p_ = n1 * PPP + E_; q_ = PPP - 1 - E_
JODD = os.environ.get("JPAR", "odd") == "odd"; TODD = not JODD        # t = j - 1
# CASE (v4): env LEFT in {e, 1, f} (e: tau = 0; 1: tau = 1, left = the letter l1 = n_0; f: rest-left path + l1 = n_{tau-1}),
#   RIGHT in {e, 1, f} (e: tau = t; 1: right = r1 = n_{tau+1}; f: r1 + rest-right path), TAUPAR in {0, 1}, SUB in {L, R} (tau even) / {K, H} (tau odd),
#   LP in {0, 1}, RP in {0, 1, 2}.
# ARGMIN restrictions (tau is a minimizer of the chain, big gamma or small eps):
#   right: T_tau <= T_{tau+1}: r1 <= b (tau even), r1 <= 3b (tau odd);   left: T_tau <= T_{tau-1}: l1 <= b - 1 (tau even), l1 <= 2b (tau odd).
LEFT = os.environ.get("LEFT", "f"); RIGHT = os.environ.get("RIGHT", "f"); TAUODD = os.environ.get("TAUPAR", "0") == "1"
SUB = os.environ.get("SUB", "L"); LP = int(os.environ.get("LP", "0")); RP = int(os.environ.get("RP", "0"))
CASE = f"{LEFT}{RIGHT}{int(TAUODD)}{SUB}{LP}{RP}"
LE, RE = LEFT == "e", RIGHT == "e"
assert not (LE and TAUODD) and not (LEFT == "1" and not TAUODD) and not (LEFT == "f" and not TAUODD and False)
assert not (RE and TAUODD != TODD), "empty right => tau = t"
assert not (RIGHT == "1" and TAUODD == TODD), "right = r1 only => t - tau = 1"
assert not (LEFT == "f" and TAUODD and False)
one = 1 + 0 * w
def path(even_len, U, V):     # nonempty path: Pi/2 <= Z <= Pi - 1 (Z >= n_first Pi/(n_first+1)); even length (>= 2): X - Z >= 3, i.e. Z <= Pi - 2
    return (4 + 2 * U + V, 5 + 3 * U + V, 2 + U + V) if even_len else (2 + 2 * U + V, 2 + 3 * U + V, 1 + U + V)
TPARITY = 0 if JODD else 1                    # parity of t = j - 1
hasL, hasR = not LE, not RE
if not TAUODD:
    if hasL and hasR:
        if SUB == "L": l1 = 1 + Hh + Lw; r1 = 1 + Lw; b = l1 + 1 + B_
        else: l1 = 1 + Lw; r1 = 2 + Lw + Hh; b = r1 + B_
    elif hasL: l1 = 1 + Lw; b = l1 + 1 + B_
    elif hasR: r1 = 1 + Hh; b = r1 + B_
    else: b = 1 + B_
else:
    l1 = 1 + 2 * Kx + LP
    if hasR:
        if SUB == "K": Kx_ = Hh + Lw; l1 = 1 + 2 * Kx_ + LP; r1 = 1 + 3 * Hh + RP; b = 1 + Kx_ + B_
        else: Hh_ = Kx + 1 + Lw; r1 = 1 + 3 * Hh_ + RP; b = 1 + Hh_ + B_
    else: b = 1 + Kx + B_
if hasL:
    # rest-left = tiers 0..tau-2 (length tau-1): tau even -> odd length >= 1; tau odd -> even length (empty iff LEFT == "1")
    PIrl, XRl, ZRl = (one, one, 0 * w) if LEFT == "1" else path(TAUODD, S0, S1)
    lodd = (not TAUODD)       # tier tau-1 is odd iff tau even
    PIL = (l1 + 1) * PIrl; XL = (l1 + 1) * XRl + (l1 if lodd else 0); ZL = (l1 + 1) * ZRl + (0 if lodd else l1)
else: PIL, XL, ZL = one, one, 0 * w
if hasR:
    PIr, XRr, ZRr = (one, one, 0 * w) if RIGHT == "1" else path((TPARITY - (1 if TAUODD else 0) - 1) % 2 == 0, R0, R1)
    PIR = (r1 + 1) * PIr; XR = (r1 + 1) * PIr + ZRr; ZR = r1 * PIr + XRr - PIr
else: PIR, XR, ZR = one, one, 0 * w
Xtau = (b + 1) * XL + (b if TAUODD else 0); Ztau = (b + 1) * ZL + (0 if TAUODD else b); PItau = (b + 1) * PIL
XP = Xtau * PIR + (XR - PIR if TAUODD else ZR); ZP = Ztau * PIR + (ZR if TAUODD else XR - PIR); PI_ = PItau * PIR
TBIG = XL * PIR; TSMALL = XL * PIR + ((XR - PIR) - ZR if TAUODD else ZR - (XR - PIR))
ctau = ZL + (0 if TAUODD else 1)
jo, je = (1 if JODD else 0), (0 if JODD else 1)
XLL = XP * (av + 1) * P + jo * (av * P + q_) + je * p_
TOD_ = os.environ.get("TPAR", "odd") == "odd"
def dom(nm):
    if nm == "Bj":
        suf = (cv + 1) * p_ + q_ if JODD != TOD_ else p_ + (cv + 1) * q_
        return av * P * (XP * (cv + 1) + ZP + cv + 1 - (0 if JODD else cv)) + suf
    if nm == "K3":
        if TOD_: return cv * XLL + ZP * (av + 1) * P + je * (av * P + q_) + jo * p_
        return cv * XLL + (av + 1) * (n1 + 1) * ZP + je * av * (n1 + 1) + jo * n1 + cv - 2
    if nm == "Btau": return b * PIR * (av + 1) * P * (2 * PIL * (cv + 1) - ctau * cv)
    if nm == "BtauF":    # full beta_tau = n_tau M_tau (c_tau (c+2) + 2 d_tau (c+1)) + sum_{tau<i<=L-1} n_i (P_{i+1} if i = T mod 2 else M_i)
        TP_ = 1 if TOD_ else 0
        match_even = (TP_ - (1 if TAUODD else 0) - 1) % 2 == 0        # right-path local index l even <=> global i = T mod 2
        Sm, So = (ZR, XR - PIR) if match_even else (XR - PIR, ZR)
        right = (av + 1) * P * ((cv + 1) * Sm + So)
        tierj = av * P * ((cv + 1) if (1 if JODD else 0) == TP_ else 1)
        suf = (cv + 1) * p_ + q_ if JODD != TOD_ else p_ + (cv + 1) * q_
        return b * PIR * (av + 1) * P * (2 * PIL * (cv + 1) - ctau * cv) + right + tierj + suf
    if nm == "Free": return 0 * w
    raise ValueError(nm)
DOM = os.environ.get("DOM", "Bj")
if DOM.startswith("Mix"):
    _, b1, b2, nu, de = DOM.split(":"); lam = flint.fmpq(int(nu), int(de)); Wd = lam * dom(b1) + (1 - lam) * dom(b2) - 1 + w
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
def dbounds(d, g):
    """upper bounds for h^D(d) = M (X_t - T) + m X_t, for sign hypotheses g; [] -> order of moduli undecided: both orders"""
    a1 = lin((g[0], d[0])) if g[0] != 0 else lin(); a2 = lin((g[1], d[1])) if g[1] != 0 else lin()
    out = []
    c12 = sgn(lin((1, a1), (-1, a2)))
    orders = [(0, 1)] if c12 is not None and c12 >= 0 else ([(1, 0)] if c12 is not None else [(0, 1), (1, 0)])
    for i, k in orders:
        si = g[i] if g[i] != 0 else 1
        bigax = (si > 0) != TODD
        T = TBIG if bigax else TSMALL
        Mi, mk = (a1, a2) if i == 0 else (a2, a1)
        if os.environ.get("BND", "1") == "1": out.append(lin((XP - T, Mi), (XP, mk)))      # d = M e_i + m e_k
        else:                                                                                  # d = (M - m) e_i + m (e_i +- e_k)
            mixed = g[0] * g[1] < 0
            out.append(lin((XP - T, Mi), (ZP + T, mk)) if mixed else lin((XP - T, Mi), (T, mk)))
    return out
def check(t):
    pf, pu1, pu2 = parts(t[0]), parts(t[1]), parts(t[2]); res = []; undec = 0
    for sim in SIMS:
        f, u1, u2 = comp(pf, sim), comp(pu1, sim), comp(pu2, sim)
        d = (lin((-1, u1)), lin((-1, u2))); g1, g2 = sgn(d[0]), sgn(d[1])
        hyps = [(g1, g2)] if (g1 is not None and g2 is not None) else [(x, y) for x in ([g1] if g1 is not None else [1, -1]) for y in ([g2] if g2 is not None else [1, -1])]
        if len(hyps) > 1: undec += 1
        cands = [bd for h in hyps for bd in dbounds(d, h)]
        res.append(all(nonneg(lin((1, f), (-1, bd))) for bd in cands))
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
    import pickle; pickle.dump(REC, open(f"{os.environ.get('OUT', 'out')}/drec_{MODE}_kU_{os.environ.get('LAST', '0')}_{os.environ.get('FORM', '4')}_{os.environ.get('JPAR', '-')}{os.environ.get('TPAR', '')}_{os.environ.get('DOM', '-').replace(':', '-')}_{CASE}_{os.environ.get('PARAM', 'new')}{'J1' if os.environ.get('J1') else ''}{'J3' if os.environ.get('J3') else ''}_{CH[0]}_{CH[1]}{os.environ.get('TAG', '')}{'_b2' if os.environ.get('BND') == '2' else ''}{'_cpl' if os.environ.get('ROWS') == 'coupled' else ''}.pkl", "wb"))
