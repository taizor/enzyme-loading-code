"""(B) final check for kinds (b), (c) by transport (Lemmas 142-144) with a domain cascade of EXACT rule forms.
Suffix tiers j+1..L-1, b = n_f = the largest suffix size.
  PARAM=II (f >= j+2):  tier j+1 (n1), S1 (Q1, e1), tier f (b = n1 + B), S2 (Q2, e2)
  PARAM=I  (f = j+1):   tier f = j+1 (b), S2 (Q2, e2)
  Q = 1 + E + G, e = E  (e = odd-tier offset of the X recursion over the segment, 0 <= e <= Q - 1).
Prefix: tier 0 = n0, tiers 1..j-1 product PI0 = 1 + S0 + S1 with odd offset S0 (J1=1: j = 1, PI0 = 1, S0 = S1 = 0).
Identities: X_t = Pi_{t+1} + O_t (O_t = odd offsets), d_i = X_{i-1} - Pi_i + [i odd],
  beta_i = n_i M_i (Pi_i (c+2) + d_i c) + c E_i + M_i - 1,  E_i = O^(i) if L-1 odd else M_i - 1 - O^(i),  O^(i) = X_{L-1} - M_i X_i,
  beta_L (T odd) = 2 Pi_L + (c-1) X_{L-1} - 1,   beta_main (T even) >= c X_{L-1} + c - 1.
Each beta is a valid lower bound for W + 1 when W >= W* (beta_i >= delta_i).
Shrink: kind (b): S = (D(X_j-1) - 1) P/(b+1);  kind (c), C0 words: S = MC * D(X_j-1) P/(b+1)  (MC = 1, or 2 when b >= 3: B3=1).
Usage: PARAM=I|II JPAR FPAR TPAR KIND=b|c [J1=1] [DOMS=...] ksp_transG.py"""
import sys, os
sys.argv = ["x", "1,1", "1"]
import flint
import ksp_risej_dec2 as Dm
B_ = Dm.B
PARAM = os.environ.get("PARAM", "II")
JODD = os.environ.get("JPAR") == "odd"; Lm1odd = os.environ.get("TPAR") == "odd"; KIND = os.environ.get("KIND", "b")
FODD = (not JODD) if PARAM == "I" else os.environ.get("FPAR") == "odd"
PREH = bool(os.environ.get("PREH"))   # expose the largest prefix tier h (1 <= h <= j-1): prefix = tier 0 + R1 + tier h + R2
S2LAST = bool(os.environ.get("S2LAST"))   # PARAM I: S2 = S2p + the last suffix tier n_{L-1} = nl <= b (b = nl + B)
names = ("A", "N0") + (("R1E", "R1G", "H", "R2E", "R2G") if PREH else ("S0", "S1")) + (("N1", "E1", "G1") if PARAM == "II" else ()) + ("B", "E2", "G2") + (("NL",) if S2LAST else ()) + ("C", "w", "U")
CTX = (flint.fmpq_mpoly_ctx if (os.environ.get("MIX") or os.environ.get("RATIO")) else flint.fmpz_mpoly_ctx).get(names, "lex"); G = dict(zip(names, CTX.gens())); w = G["w"]
av, n0 = 1 + G["A"], 1 + G["N0"]
cv = (int(os.environ["CFIX"]) + 0 * G["C"]) if os.environ.get("CFIX") else int(os.environ.get("CMIN", "1")) + G["C"]   # c = n_L split
if PREH:
    HODD = os.environ.get("HPAR") == "odd"; hh = (int(os.environ["HFIX"]) + 0 * G["H"]) if os.environ.get("HFIX") else int(os.environ.get("HMIN", "1")) + G["H"]
    eR1, gR1 = G["R1E"], G["R1G"]; eR2, gR2 = G["R2E"], G["R2G"]
    if os.environ.get("R1ST"):   # all-ones segment: 2e >= g - 1, 2g >= e - 1  <=  e = 2u + v + s, g = u + 2v + t, (s, t) in {00, 10, 01}
        v_ = int(os.environ.get("R1VMIN", "0")) + G["R1E"] + 0 * G["R1G"]; md = os.environ["R1ST"]
        if os.environ.get("R1V0"): v_ = 0 * v_
        if md in ("00", "10", "01"):
            s_, t_ = int(md[0]), int(md[1]); eR1, gR1 = 2 * G["R1E"] + G["R1G"] + s_, G["R1E"] + 2 * G["R1G"] + t_
        else:   # exact all-ones families (e, g): ending even: (2v, v), (v, 2v+1); ending odd: (v, 2v), (2v+1, v)
            if md in ("CoA", "CoS1", "CoS2", "CeA", "CeS1", "CeS2"):
                # >= 2 tiers, all <= hh, realizable region = conv{V0, V1, V2} + cone; ending odd: e >= 1, g >= 2, e <= (2hh+1) g, g <= 2hh e:
                # V0 = (1,2), V1 = (1, 2hh), V2 = (4hh+2, 2), directions d1 = (2hh+1, 1), d2 = (1, 2hh).  A = V0 + cone;
                # S1 = (1, 2 + (2hh-2) u) + w d2;  S2 = (1 + (4hh+1) u, 2) + w d1   (u = U in [0,1], cleared in pos).  Ending even: mirror.
                s_, t_, u_ = G["R1E"], G["R1G"], G["U"]
                if md.endswith("A"): a_, b_ = 1 + (2 * hh + 1) * s_ + t_, 2 + s_ + 2 * hh * t_
                elif md.endswith("S1"): a_, b_ = 1 + t_ + 0 * s_, 2 + (2 * hh - 2) * u_ + 2 * hh * t_
                else: a_, b_ = 1 + (4 * hh + 1) * u_ + (2 * hh + 1) * s_, 2 + s_
                eR1, gR1 = (a_, b_) if md.startswith("Co") else (b_, a_)
            elif md in ("Co", "Ce", "So", "Se"):   # R1 tiers <= hh: >= 2 tiers -> cone (apex 0, real s, t); one tier -> exact
                s_, t_ = G["R1E"], G["R1G"]
                if md == "Co": eR1, gR1 = (2 * hh + 1) * s_ + t_, s_ + 2 * hh * t_
                elif md == "Ce": eR1, gR1 = 2 * hh * s_ + t_, s_ + (2 * hh + 1) * t_
                elif md == "So": eR1, gR1 = 1 + s_ + 0 * t_, 0 * s_
                else: eR1, gR1 = 0 * s_, 1 + t_ + 0 * s_
            else: eR1, gR1 = {"Ev": (2 * v_, v_), "Eo": (v_, 2 * v_ + 1), "Ov": (v_, 2 * v_), "Oo": (2 * v_ + 1, v_)}[md]
    if os.environ.get("R2EMPTY"): eR2, gR2 = 0 * eR2, 0 * gR2
    if os.environ.get("R2ST"):    # R2 tiers <= hh, same charts as R1ST (Co/Ce/So/Se)
        md2 = os.environ["R2ST"]; s_, t_ = G["R2E"], G["R2G"]
        if md2 == "Co": eR2, gR2 = (2 * hh + 1) * s_ + t_, s_ + 2 * hh * t_
        elif md2 == "Ce": eR2, gR2 = 2 * hh * s_ + t_, s_ + (2 * hh + 1) * t_
        elif md2 == "So": eR2, gR2 = 1 + s_ + 0 * t_, 0 * s_
        else: eR2, gR2 = 0 * s_, 1 + t_ + 0 * s_
    QR1 = 1 + eR1 + gR1; QR2 = 1 + eR2 + gR2
    Xh1 = QR1 * (n0 + 1) + eR1; Xh = (hh + 1) * Xh1 + (hh if HODD else 0); PIh = (n0 + 1) * QR1
    PI0 = QR1 * (hh + 1) * QR2; S0 = QR2 * Xh + eR2 - (n0 + 1) * PI0
elif os.environ.get("J1"): PI0 = 1 + 0 * G["S0"]; S0 = 0 * G["S0"]
else: PI0 = 1 + G["S0"] + G["S1"]; S0 = G["S0"]
B3 = 2 if os.environ.get("B3") else 0      # B3=1: b >= 3 (C0 shrink 2 P/(b+1));  BFIX=1|2: b fixed (C0 shrink P/2)
BFIX = int(os.environ.get("BFIX", "0"))
XP = (n0 + 1) * PI0 + S0; PIj = (n0 + 1) * PI0
Xj = (av + 1) * XP + (av if JODD else 0); PIj1 = PIj * (av + 1)
# segment modes (number of tiers): empty -> Q = 1; odd -> Q >= 2; even (nonempty) -> Q >= 4.  Default: Q2 >= 2 (PARAM I), Q >= 1 else
def seg(mode, E, Gg, dflt):
    if mode == "empty": return 1 + 0 * E, 0 * E
    # >= 2 tiers, ending on an even tier: g >= 1 (last tier), e >= 2 (the tier before, weight >= 2); ending odd: e >= 1, g >= 2
    if mode == "multi_e": return 4 + E + Gg, 2 + E
    if mode == "multi_o": return 4 + E + Gg, 1 + E
    if mode == "one_odd": return 2 + E + 0 * Gg, 1 + E          # a single odd tier: e = n = Q - 1
    if mode == "one_even": return 2 + E + 0 * Gg, 0 * E          # a single even tier: e = 0
    q0 = {"odd": 2, "even": 4, "odd3": 8}.get(mode, dflt)
    # Q = q0 + E + G with e = E + t, t in [0, q0-1] (env ESH1 / ESH2 per segment): the union over t covers 0 <= e <= Q-1.
    # (Before Nov 19 the offset was e = E only, i.e. e <= Q - q0: realizable points with e > Q - q0 were missed for q0 > 1.)
    return q0 + E + Gg, E + int(os.environ.get(seg.tag, "0"))
seg.tag = "ESH2"; Q2, e2 = seg(os.environ.get("S2MODE"), G["E2"], G["G2"], 2 if PARAM == "I" else 1); seg.tag = "ESH1"
if os.environ.get("S2ONE"): Q2, e2 = 2 + G["E2"] + G["G2"], 0 * G["E2"]   # S2 = one even tier (n_{L-1} = Q2 - 1, odd offset 0)
if PARAM == "II":
    n1 = (int(os.environ["N1FIX"]) + 0 * G["N1"]) if os.environ.get("N1FIX") else int(os.environ.get("N1MIN", "1")) + G["N1"]; bv = int(os.environ.get("BSH", "0")) + ((BFIX + 0 * G["B"]) if BFIX else (int(os.environ.get("BMIN", "1")) + G["B"] if os.environ.get("BFREE") else n1 + G["B"] + B3)); Q1, e1 = seg(os.environ.get("S1MODE"), G["E1"], G["G1"], 1)
    Xj1 = (n1 + 1) * Xj + (n1 if not JODD else 0)
    Xf1 = Q1 * Xj1 + e1; PIf = PIj1 * (n1 + 1) * Q1
else:
    bv = (BFIX + 0 * G["B"]) if BFIX else int(os.environ.get("BMIN", "1")) + G["B"] + B3; Xf1 = Xj; PIf = PIj1
if os.environ.get("CREL"): cv = bv + int(os.environ["CREL"]) + G["C"]          # region c >= b + CREL
if os.environ.get("BREL"):                                                         # region b >= c + BREL (b = c + BREL + B)
    assert PARAM == "I"; bv = cv + int(os.environ["BREL"]) + G["B"]
    if PARAM == "I": Xf1 = Xj; PIf = PIj1
if os.environ.get("S2CONE"):   # S2 has >= 2 tiers, all <= b: (e, g) in the cone {(2b,1),(1,2b+1)} (ending even) or {(2b+1,1),(1,2b)} (odd)
    _s, _t = G["E2"], G["G2"]
    if Lm1odd: e2 = (2 * bv + 1) * _s + _t; g2_ = _s + 2 * bv * _t
    else: e2 = 2 * bv * _s + _t; g2_ = _s + (2 * bv + 1) * _t
    Q2 = 1 + e2 + g2_
if S2LAST:
    nl = 1 + G["NL"]; bv = nl + G["B"]; Xf1 = Xj; PIf = PIj1
    Q2p, e2p = Q2, e2
    Xf = (bv + 1) * Xf1 + (bv if FODD else 0); XL2 = Q2p * Xf + e2p; XL = (nl + 1) * XL2 + (nl if Lm1odd else 0)
    Q2 = Q2p * (nl + 1); e2 = XL - Q2 * Xf; PIL1 = PIf * (bv + 1) * Q2p
Xf = (bv + 1) * Xf1 + (bv if FODD else 0); XL = Q2 * Xf + e2; PIL = PIf * (bv + 1) * Q2
P = ((n1 + 1) * Q1 * (bv + 1) * Q2 if PARAM == "II" else (bv + 1) * Q2)
def beta(ni, Mi, PIi, di, Xi):
    O = XL - Mi * Xi; E = O if Lm1odd else Mi - 1 - O
    return ni * Mi * (PIi * (cv + 2) + di * cv) + cv * E + Mi - 1
DOMS = {}
DOMS["B0"] = beta(n0, PI0 * (av + 1) * P, 1, 0, n0 + 1)
if PREH: DOMS["Bh"] = beta(hh, QR2 * (av + 1) * P, PIh, Xh1 - PIh + (1 if HODD else 0), Xh)
DOMS["Bj"] = beta(av, P, PIj, XP - PIj + (1 if JODD else 0), Xj)
DOMS["Bf"] = beta(bv, Q2, PIf, Xf1 - PIf + (1 if FODD else 0), Xf)
if PARAM == "II": DOMS["Bj1"] = beta(n1, Q1 * (bv + 1) * Q2, PIj1, Xj - PIj1 + (0 if JODD else 1), Xj1)
DOMS["Blast"] = (cv - 1) * XL + 2 * PIL - 1 if Lm1odd else cv * XL + cv - 1   # T odd: beta_L exact; T even: <= beta_main
if os.environ.get("LASTX") and not Lm1odd:   # T even, exact beta_main = c X_{L-1} + (2 Pi_L - X_{L-1})/(n_{L-1}+1) + c - 1
    # (2 Pi_L - X_{L-1})/(n_{L-1}+1) >= (2 Pi_L - X_{L-1})/Q2 >= 2 Pi_f (b+1) - X_f - e2  (n_{L-1}+1 <= Q2);  S2 empty: exact 2 Pi_f - X_{f-1}
    DOMS["Blast"] = cv * XL + cv - 1 + ((2 * PIf - Xf1) if (PARAM == "II" and os.environ.get("S2MODE") == "empty") else (2 * PIf * (bv + 1) - Xf - e2))
    if S2LAST: DOMS["Blast"] = cv * XL + cv - 1 + 2 * PIL1 - XL2          # exact: (2 Pi_L - X_{L-1})/(nl+1) = 2 Pi_{L-1} - X_{L-2}
if S2LAST: DOMS["Bl1"] = beta(nl, 1, PIL1, XL2 - PIL1 + (1 if Lm1odd else 0), XL)
_SUB = None
if os.environ.get("SUBS"):   # region split on the final variables: "B=+3" (B -> B + 3, i.e. B >= 3), "C==2" (C fixed to 2)
    _m = {}
    for it_ in os.environ["SUBS"].split(","):
        v_, r_ = it_.split("=", 1)
        _m[v_] = ("fix", int(r_[1:])) if r_.startswith("=") else ("add", int(r_[1:]))
    _SUB = [(G[n_] + _m[n_][1] if _m[n_][0] == "add" else 0 * G[n_] + _m[n_][1]) if n_ in _m else G[n_] for n_ in names]
if os.environ.get("RATIO"):   # "E2,G2,k,c": region E2 >= c and G2 >= (E2 - c)/k:  E2 -> c + E2, G2 -> E2/k + G2
    _ea, _ga, _k, _c = os.environ["RATIO"].split(","); _k, _c = int(_k), int(_c)
    _base = _SUB if _SUB is not None else list(CTX.gens())
    _SUB = [(_base[i] + _c if n_ == _ea else (_base[names.index(_ea)] * flint.fmpq(1, _k) + _base[i] if n_ == _ga else _base[i])) for i, n_ in enumerate(names)]
if os.environ.get("CONE"):   # "E,G,k": E -> k E + G, G -> E + k G  (the cone G >= E/k, E >= G/k), applied after SUBS
    _ea, _ga, _k = os.environ["CONE"].split(","); _k = int(_k)
    _base = _SUB if _SUB is not None else list(CTX.gens()); _ie, _ig = names.index(_ea), names.index(_ga)
    _SUB = [(_base[_ie] * _k + _base[_ig] if i == _ie else (_base[_ie] + _base[_ig] * _k if i == _ig else _base[i])) for i in range(len(names))]
# STRIPS for an S2 segment of >= 2 tiers, all <= b (multi_e: e = 2+E2, g = 1+G2; multi_o: e = 1+E2, g = 2+G2), x = E2 or G2 offsets.
# Realizable: x <= 2b y + (2b-2), y <= (2b+1) x + (4b+1) (ending even; roles of e, g swapped when ending odd).
#   SCH=1: x = 2b s + t, y = s + (2b+1) t (the cone);  SCH=2: x = 2b y + (2b-2) u;  SCH=3: y = (2b+1) x + (4b+1) u;  u in [0,1]
#   (u = U/(1+U), cleared by (1+U)^deg).  x = the "big" coordinate: E2 for multi_e, G2 for multi_o.
_SCH = os.environ.get("SCH")
def _homog(q):
    iu = names.index("U"); dct = q.to_dict(); d = max((k[iu] for k in dct), default=0)
    if d == 0: return q
    U_ = CTX.gens()[iu]; out = 0 * U_
    byk = {}
    for k, c in dct.items():
        kk = list(k); e_ = kk[iu]; kk[iu] = 0; byk.setdefault(e_, {})[tuple(kk)] = c
    for e_, dd in byk.items(): out = out + CTX.from_dict(dd) * U_ ** e_ * (1 + U_) ** (d - e_)
    return out
KEPT = []
def pos(q):
    if not hasattr(q, "compose"): return q >= 0
    if _SUB is not None: q = q.compose(*_SUB, ctx=CTX)
    if os.environ.get("TEVREG"):   # region of TEV=ii: g2 <= 2 e2 (multi_e offsets: G2 <= 2 E2 + 3): cone chart, or strips G2 = 2 E2 + k
        ie_, ig_ = names.index("E2"), names.index("G2"); gs_ = CTX.gens(); sb_ = list(gs_); r_ = os.environ["TEVREG"]
        if r_ == "c": sb_[ie_] = gs_[ie_] + gs_[ig_]; sb_[ig_] = 2 * gs_[ig_]
        elif r_ == "cb":   # also e2 <= 2b g2 (tiers <= b): s = (4b-1) sigma, t = sigma + tau  (E2 = s + t, G2 = 2t)
            sg_, ta_ = gs_[ie_], gs_[ig_]; sb_[ie_] = (4 * bv - 1) * sg_ + sg_ + ta_; sb_[ig_] = 2 * (sg_ + ta_)
        elif r_ == "cbs":  # the strip s = (4b-1) t + (2b-2) u, u in [0,1] (U), t = G2/2 ... E2 = s + t, G2 = 2t
            t_ = gs_[ig_]; sb_[ie_] = (4 * bv - 1) * t_ + (2 * bv - 2) * gs_[names.index("U")] + t_; sb_[ig_] = 2 * t_
        else: sb_[ig_] = 2 * gs_[ie_] + int(r_)
        q = q.compose(*sb_, ctx=CTX)
        if r_ == "cbs": q = _homog(q)
    if _SCH:
        ix, iy = (names.index("E2"), names.index("G2")) if os.environ.get("S2MODE") == "multi_e" else (names.index("G2"), names.index("E2"))
        gx, gy, gu = CTX.gens()[ix], CTX.gens()[iy], CTX.gens()[names.index("U")]
        sb = list(CTX.gens())
        if _SCH == "1": sb[ix] = 2 * bv * gx + gy; sb[iy] = gx + (2 * bv + 1) * gy
        elif _SCH == "2": sb[ix] = 2 * bv * gy + (2 * bv - 2) * gu
        else: sb[iy] = (2 * bv + 1) * gx + (4 * bv + 1) * gu
        q = _homog(q.compose(*sb, ctx=CTX)) if _SCH != "1" else q.compose(*sb, ctx=CTX)
    if os.environ.get("POLYA"):   # multiply by (1 + sum of the variables)^k: same sign on the orthant, often removes negative coefficients
        sm = 1 + sum(g_ for n_, g_ in zip(names, CTX.gens()) if n_ in os.environ.get("POLYAV", ",".join(names)).split(","))
        q = q * sm ** int(os.environ["POLYA"])
    if os.environ.get("R1ST", "").endswith(("S1", "S2")) or os.environ.get("HOMOG"): q = _homog(q)
    if os.environ.get("KEEPQ"): KEPT.append(q)
    if q.is_zero() or min(q.coeffs()) >= 0: return True
    return bool(os.environ.get("AMGM")) and amgm(q)
def amgm(q):
    """AM-GM pair certificate on the orthant: each negative term -a x^v is covered by p x^u1 + r x^u2 with u1 + u2 = 2v, 4pr >= a^2,
    p, r taken (exactly, as Fractions) from the remaining positive coefficients."""
    from fractions import Fraction as Fr
    import math
    d = {tuple(int(t) for t in k): Fr(int(c.p), int(c.q)) if hasattr(c, "q") else Fr(int(c)) for k, c in q.to_dict().items()}
    posd = {k: c for k, c in d.items() if c > 0}; negs = sorted(((k, -c) for k, c in d.items() if c < 0), key=lambda x: -x[1])
    keys = list(posd)
    for v, a in negs:
        tw = tuple(2 * t for t in v); cands = []
        for u1 in keys:
            u2 = tuple(x - y for x, y in zip(tw, u1))
            if min(u2) < 0 or u2 not in posd or u1 >= u2: continue
            cands.append((u1, u2))
        cands.sort(key=lambda pr: -(posd[pr[0]] * posd[pr[1]]))
        for u1, u2 in cands:
            r1, r2 = posd[u1], posd[u2]
            if r1 <= 0 or r2 <= 0: continue
            cap = 4 * r1 * r2
            if cap >= a * a:
                lam = Fr(math.sqrt(float(a * a / cap))).limit_denominator(10**12) * Fr(1000001, 1000000)
                lam = min(lam, Fr(1))
                if 4 * (lam * r1) * (lam * r2) < a * a: lam = Fr(1)
                posd[u1] = r1 - lam * r1; posd[u2] = r2 - lam * r2; a = Fr(0); break
            else:
                a = a - Fr(math.sqrt(float(cap))).limit_denominator(10**12) * Fr(999999, 1000000)
                posd[u1] = Fr(0); posd[u2] = Fr(0)
                if a <= 0: break
        if a > 0: return False
    return True
dl = [d for d in os.environ.get("DOMS", ",".join(DOMS)).split(",") if d in DOMS]
mixes = [m for m in os.environ.get("MIX", "").split(",") if m and all(x in DOMS for x in m.split(":")[:2])]          # MIX=Bj:Bf:1:2  (W+1 >= (1/2) Bj + (1/2) Bf)
results = {}; PR = {}; EXD = {}; KQ = {}
nv = len(names)
for dn in dl + mixes:
    if ":" in dn:
        a_, b_, nu, de = dn.split(":"); lam = flint.fmpq(int(nu), int(de))
        W1 = DOMS[a_] * lam + DOMS[b_] * (1 - lam) + w           # W + 1 >= lam beta_a + (1 - lam) beta_b
    else: W1 = DOMS[dn] + w
    Wd = W1 - 1
    Dn = W1 + 2 * (av + 1) * XP; rn = Xj * Dn; kn = P * 2 * rn
    if os.environ.get("KEXACT"):   # kappa_{L-1} = rho sum_{t>j} prod_{k=t}^{L-1}(n_k+1) <= rho K, segment sums <= 2Q - 2
        Kf = ((bv + 1) * Q2 + 2 * Q2 - 2) if PARAM == "I" else (P + (2 * Q1 - 2) * (bv + 1) * Q2 + (bv + 1) * Q2 + 2 * Q2 - 2)
        kn = Kf * rn
    if not Lm1odd: An = Dn * W1 * (XL - 1) + kn; Bn = Dn * W1 * XL + kn
    else: An = Dn * W1 * XL + kn; Bn = Dn * W1 * (XL - 1) + kn
    mq = ((n1 + 1) * Q1 * Q2 if PARAM == "II" else Q2)
    if KIND in ("b", "d"): Sn = (Dn * (Xj - 1) - W1) * W1 * mq
    else: Sn = (2 if B3 else (3 if BFIX == 2 else 1)) * Dn * (Xj - 1) * W1 * mq
    H = 2 if (KIND == "c" and BFIX == 2) else 1
    if KIND == "d" and BFIX == 2: H = 1
    if KIND == "d":   # f = FIRST largest suffix tier; S >= min((D(X_{f-1}-1)-1) Q2  [DSUB=a],  (D(X_j-1)-1) P/b  [DSUB=b, scaled by b])
        # sided: the -1 of Lemma 143 (FC:00/10, t even, upper side) reaches the U-lower / K-upper end at L-1 only if T is even
        sig_lo = 1 if (not Lm1odd or not os.environ.get("SIDED")) else 0
        if os.environ.get("D1"): sig_lo = 0      # non-exit letters (X, C1 in U; X, FC in K): exact shrink D(X-1), no -1 (XC1 test)
        sg_hi = 0 if os.environ.get("D1") else 1
        if os.environ.get("DSUB", "a") == "a":
            Sn = (Dn * (Xf1 - 1) - sg_hi * W1) * W1 * Q2; Sn_lo = (Dn * (Xf1 - 1) - sig_lo * W1) * W1 * Q2; H = 1
            if os.environ.get("D1") and Lm1odd and not os.environ.get("NOX"): Sn_lo = Sn_lo + W1 * W1 * Q2     # X side at L-1 (T odd: the lower end) gets one more (NOX: C0 n=1 at an even s)
            if os.environ.get("D1") and not Lm1odd and os.environ.get("TEV"):
                # T even, U-lower end: min over the defect tier s: s = f gives the carrier slack 2 n_u at every odd tier u of S2 (>= 2 e2);
                # s > f gives D b Q2/(b+1) more (X_t - 1 >= (n_t+1)(X_{t-1}-1) + n_t).  TEV=i / ii tests each lower bound.
                if os.environ["TEV"] == "i": Sn_lo = Sn_lo + 2 * e2 * W1 * W1
                else: Sn = Sn * (bv + 1); Sn_lo = Sn_lo * (bv + 1) + Dn * W1 * bv * Q2; H = bv + 1
        else: Sn = (Dn * (Xj - 1) - sg_hi * W1) * W1 * P; Sn_lo = (Dn * (Xj - 1) - sig_lo * W1) * W1 * P; H = bv          # b = 2: S = (3/2) D(X_j-1) mq, everything doubled
    if KIND == "e":   # exit at tier f: W - 1 - n - rho (n+2) - n (D X_{f-1} + kappa_{f-1}) >= 0, kappa_{f-1} <= 2 Q' rho, Q' = prod_{j<k<f}(n_k+1)
        Qp = (n1 + 1) * Q1 if PARAM == "II" else 1 + 0 * w
        e = W1 * W1 * (W1 - 1 - bv) - rn * (bv + 2) - bv * (Dn * W1 * Xf1 + 2 * Qp * rn)
        results[dn] = {("e", 0): pos(e)}; print(dn, "kind e:", pos(e), flush=True); continue
    ok = {}
    for ci, ents in enumerate(B_.GEN2F):
        col = [0] * 9
        for jj, f in ents: col[jj] = f(cv, Wd)
        isc = any(not (isinstance(x, int) and x == 0) for x in col[6:])
        if KIND == "d2":
            if not isc: continue
            Qp = (n1 + 1) * Q1 if PARAM == "II" else 1 + 0 * w
            Ee = W1 * W1 * (W1 - 1 - bv) - rn * (bv + 2) - bv * (Dn * W1 * Xf1 + 2 * Qp * rn)
            for U in (True, False):
                xb = col[0:3] if U else col[3:6]
                if all(isinstance(e_, int) and e_ == 0 for e_ in xb): continue
                lead, oth, x2 = (xb[0], xb[1], xb[2]) if U else (xb[1], xb[0], xb[2])
                good = all(pos(W1 * W1 * lead + so * rn * oth + x2 * end + col[8] * Ee) for so in (1, -1) for end in ((-An, Bn) if U else (-Bn, An)))
                ok[(ci, U)] = good
            continue
        if isc != (KIND in ("c", "d")): continue      # KIND=d: kind-(c) columns, words with a non-C0 letter: kind-(b) shrink
        for U in (True, False):
            xb = col[0:3] if U else col[3:6]
            if all(isinstance(e, int) and e == 0 for e in xb): continue
            lead, oth, x2 = (xb[0], xb[1], xb[2]) if U else (xb[1], xb[0], xb[2])
            good = True
            for so in (1, -1):
                for k_, end in enumerate((-An if U else -Bn, Bn if U else An)):
                    sh = Sn
                    if KIND == "d" and (k_ == 0) == U: sh = Sn_lo          # U lower end (k_ = 0) or K upper end (k_ = 1)
                    e = H * (W1 * W1 * lead + so * rn * oth) + x2 * (H * end + (sh if k_ == 0 else -sh))
                    if os.environ.get("PT"):
                        ptv = [int(x) for x in os.environ["PT"].split(",")]
                        v = e(*ptv); print("   PT", dn, ci, U, so, k_, float(v) / float(abs((W1 * W1 * lead)(*ptv)) or 1))
                    if os.environ.get("DUMPEX") and (ci, U) in ((20, False), (21, False), (24, True), (25, True)): EXD.setdefault(dn, []).append((e, W1 * W1 * lead))
                    _ok_e = pos(e)
                    if os.environ.get("KEEPQ") and (ci, U) in ((20, False), (21, False), (24, True), (25, True)): KQ.setdefault(dn, []).append(KEPT[-1])
                    if not _ok_e:
                        good = False
                        if os.environ.get("PROBE"):
                            import random; random.seed(3); mn = None; arg = None
                            for _ in range(int(os.environ.get("NPR", "800"))):
                                pt = [random.choice([0, 0, 1, 2, 5, 20, 100, 1000, 10**5]) for _ in range(nv)]; val = int(e(*pt))
                                if mn is None or val < mn: mn, arg = val, pt
                            PR.setdefault((ci, U), {})[dn] = (mn, arg)
            ok[(ci, U)] = good
    results[dn] = ok
    print(dn, sum(ok.values()), "of", len(ok), flush=True)
keys = next(iter(results.values())).keys()
bad = [k for k in keys if not any(r.get(k) for r in results.values())]
print(f"PARAM {PARAM} JPAR {os.environ.get('JPAR')} FPAR {'odd' if FODD else 'even'} TPAR {os.environ.get('TPAR')} KIND {KIND} S1 {os.environ.get('S1MODE')} S2 {os.environ.get('S2MODE')} N1FIX {os.environ.get('N1FIX')} J1 {bool(os.environ.get('J1'))} B3 {bool(B3)} BFIX {BFIX}: "
      f"{len(keys)} cases, failing on every domain: {len(bad)} {bad[:10]}", flush=True)
for k in bad:
    if k in PR: print("  probe", k, PR[k])
