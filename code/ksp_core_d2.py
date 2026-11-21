"""(D) for core tails via the chain gap G as a parameter (no tau-cases):
  Lemma A (prefix):  max_{sigma<=t} beta_sigma >= (a+1)P[(c+1)(X_t - gamma_t) + gamma_t] + tier_j + suffix     (T odd; big axis, gamma)
                     max_{sigma<=t} beta_sigma >= (a+1)P[(c+1)(X_t - eps_t) + eps_t/2] + tier_j + suffix    (T even; small axis, eps)
  test:  t_f >= M (X_t - G) + m X_t  on  W + 1 >= the Lemma-A bound, for every G >= 1 (G = gamma or eps; a superset).
Variables A, N1, E, F, C, Gv (G = 1 + Gv), S0, S1 (prefix path of length j), w.   env JPAR, TPAR, DOM in {LA, Bj, K3, Mix:..}.
Usage: ksp_core_d2.py gen i m"""
import sys, os
_a = sys.argv[:]; sys.argv = ["x", "build"]
import sympy as sp, flint
import ksp_core_sym as CS
SY = (CS.a, CS.c, CS.W, CS.G, CS.V1, CS.V2, CS.TH, CS.RB)
_K = flint.fmpq_mpoly_ctx if os.environ.get("QQ") else flint.fmpz_mpoly_ctx
CTX = _K.get(("A", "N1", "E", "F", "C", "Gv", "S0", "S1", "w"), "lex"); A_, N1, E_, F_, C_, Gv, S0, S1, w = CTX.gens()
C1x = _K.get(("a", "c", "W", "G", "V1", "V2"), "lex")
MODE = _a[1]; CH = (int(_a[2]), int(_a[3])) if len(_a) > 3 else (0, 1)
n1, av, cv = 1 + N1, 1 + A_, 1 + C_
PPP = 2 + 2 * E_ + F_; P = (n1 + 1) * PPP; p_ = n1 * PPP + E_; q_ = PPP - 1 - E_
JODD = os.environ.get("JPAR", "odd") == "odd"; TODD = not JODD        # t = j - 1
TOD_ = os.environ.get("TPAR", "odd") == "odd"
def path(even_len, U, V):
    return (4 + 2 * U + V, 5 + 3 * U + V, 2 + U + V) if even_len else (2 + 2 * U + V, 2 + 3 * U + V, 1 + U + V)
PI_, XP, ZP = path(not JODD, S0, S1)        # prefix = tiers 0..j-1, length j
Gp = 1 + Gv
if os.environ.get("DOM", "LA") in ("LAZ", "LAE") or os.environ.get("DOM", "").startswith("Mix:LAZ"):   # prefix path with G <= X/2 (QQ):
    if os.environ.get("GCASE", "i") == "i": Gp = 1 + Gv; Uu = flint.fmpq(2, 3) * Gv + S0; Vv = S1          # 3U >= 2Gv
    else: Gp = 1 + flint.fmpq(3, 2) * S0 + Gv; Uu = S0; Vv = 2 * Gv + S1                                   # 3U < 2Gv: V >= 2Gv - 3U
    PI_, XP, ZP = path(not JODD, Uu, Vv)
elif os.environ.get("DOM", "LA").startswith("LA"): XP = 2 * Gp + S0     # gamma, eps <= X_{t-1} <= X_t / 2  (X_t >= (n_t+1) X_{t-1});  Z not used by LA
jo, je = (1 if JODD else 0), (0 if JODD else 1)
XLL = XP * (av + 1) * P + jo * (av * P + q_) + je * p_
suf = (cv + 1) * p_ + q_ if JODD != TOD_ else p_ + (cv + 1) * q_
tierj = av * P * ((cv + 1) if JODD == TOD_ else 1)
def dom(nm):
    if nm == "LA":
        if TOD_: return (av + 1) * P * ((cv + 1) * (XP - Gp) + Gp) + tierj + suf
        return (av + 1) * P * ((cv + 1) * (XP - Gp)) + ((av + 1) * P * Gp) / 2 + tierj + suf if os.environ.get("QQ") else None
    if nm == "LAZ":   # Lemma A_gamma (T odd): extra >= (3 Z_t - gamma - 1)/4
        assert TOD_; return (av + 1) * P * ((cv + 1) * (XP - Gp) + (3 * ZP - Gp - 1) / 4) + tierj + suf
    if nm == "LAE":   # Lemma A_eps (T even): extra >= (X_t - eps)/4
        assert not TOD_; return (av + 1) * P * ((cv + 1) * (XP - Gp) + (XP - Gp) / 4) + tierj + suf
    if nm == "LA4":   # Lemma A with extra >= (X_t - G)/4 (both chains, numerically)
        return ((av + 1) * P * (4 * cv + 5) * (XP - Gp)) / 4 + tierj + suf
    if nm == "LA2":   # even T, integer version with eps/2 dropped to 0 (weaker)
        return (av + 1) * P * (cv + 1) * (XP - Gp) + tierj + suf
    if nm == "Bj": return av * P * (XP * (cv + 1) + ZP + cv + 1 - (0 if JODD else cv)) + suf
    if nm == "K3":
        if TOD_: return cv * XLL + ZP * (av + 1) * P + je * (av * P + q_) + jo * p_
        return cv * XLL + (av + 1) * (n1 + 1) * ZP + je * av * (n1 + 1) + jo * n1 + cv - 2
    raise ValueError(nm)
DOM = os.environ.get("DOM", "LA")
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
WRONGAX = [0]
def dbounds(d, g):
    a1 = lin((g[0], d[0])) if g[0] != 0 else lin(); a2 = lin((g[1], d[1])) if g[1] != 0 else lin()
    out = []; c12 = sgn(lin((1, a1), (-1, a2)))
    orders = [(0, 1)] if c12 is not None and c12 >= 0 else ([(1, 0)] if c12 is not None else [(0, 1), (1, 0)])
    for i, k in orders:
        si = g[i] if g[i] != 0 else 1
        bigax = (si > 0) != TODD
        if bigax != TOD_: WRONGAX[0] += 1; return None       # Lemma A covers (gamma, T odd) and (eps, T even) only
        Mi, mk = (a1, a2) if i == 0 else (a2, a1)
        mixed = g[0] * g[1] < 0
        if os.environ.get("DOM", "") == "LAE":
            if bigax: return None
            # small side: same sign (both axes small): h^D <= (M + m)(X - eps);  mixed (minor axis big): h^D <= M (X - eps) + m (X - 1)
            out.append(lin((XP - Gp, Mi), (XP - 1, mk)) if mixed else lin((XP - Gp, Mi), (XP - Gp, mk)))
        elif os.environ.get("DOM", "") == "LAZ" or os.environ.get("DOM", "").startswith("Mix:LAZ"):
            if not bigax: return None
            # big side: mixed (Cor 120, h_big = X x + Z z):  h^D <= M (X - G) + m Z;  same sign (both axes big):  h^D <= (M + m)(X - G)
            out.append(lin((XP - Gp, Mi), (ZP, mk)) if mixed else lin((XP - Gp, Mi), (XP - Gp, mk)))
        else: out.append(lin((XP - Gp, Mi), (XP, mk)))
    return out
def check(t):
    pf, pu1, pu2 = parts(t[0]), parts(t[1]), parts(t[2]); res = []; undec = 0
    for sim in SIMS:
        f, u1, u2 = comp(pf, sim), comp(pu1, sim), comp(pu2, sim)
        d = (lin((-1, u1)), lin((-1, u2))); g1, g2 = sgn(d[0]), sgn(d[1])
        hyps = [(g1, g2)] if (g1 is not None and g2 is not None) else [(x, y) for x in ([g1] if g1 is not None else [1, -1]) for y in ([g2] if g2 is not None else [1, -1])]
        if len(hyps) > 1: undec += 1
        cands = []; okax = True
        for h in hyps:
            bd = dbounds(d, h)
            if bd is None: okax = False; break
            cands += bd
        res.append(okax and all(nonneg(lin((1, f), (-1, bd))) for bd in cands))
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
    import pickle; pickle.dump(REC, open(f"{os.environ.get('OUT', 'out')}/d2rec_{MODE}_kU_{os.environ.get('LAST', '0')}_{os.environ.get('FORM', '4')}_{os.environ.get('JPAR', '-')}{os.environ.get('TPAR', '')}_{os.environ.get('DOM', '-').replace(':', '-')}{os.environ.get('GCASE', '')}_{os.environ.get('PARAM', 'new')}{'J1' if os.environ.get('J1') else ''}{'J3' if os.environ.get('J3') else ''}_{CH[0]}_{CH[1]}{os.environ.get('TAG', '')}{'_b2' if os.environ.get('BND') == '2' else ''}{'_cpl' if os.environ.get('ROWS') == 'coupled' else ''}.pkl", "wb"))
