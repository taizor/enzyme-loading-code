"""(D) for the 24 exceptional coupled U parts in the class j even, T even (t = j - 1 odd; mixed SMALL side), one-step exposure.
 last prefix letter b = n_t; level t-1 (even) invariants: path (Pi0, X0, Z0) (odd length), eps0, gamma0, extra0.
 Facts used (all proved):  X = (b+1) X0 + b,  Z = (b+1) Z0;  eps_t = min(X0, (b+1) eps0 + b);  gamma_t = min(X0, (b+1) gamma0);
   case A (eps_t = X0): the prefix part of beta_t equals (c+1)(X - eps) + b Z0  (extra = b Z0);
   case B (eps_t = (b+1) eps0 + b): extra_t = (b+1) extra0 + b with extra0 >= (X0 - eps0 + 1)/4 (Lemma 132 at level t-1);
   chain relation: 2 gamma_s >= eps_s + 1 (odd s or s = 0), 2 gamma_s >= eps_s + 3 (even s >= 2);  eps0 <= X0/2.
   dead bound (small side): mixed: M (X - eps) + m (X - gamma_t), with X - gamma_t = max(X - X0, X - (b+1) gamma0); same sign: (M + m)(X - eps).
 env: LVL in {0, g} (t-1 = 0: X0 = n0 + 1, Z0 = n0, eps0 = gamma0 = 1;  g: t-1 >= 2), CASEE in {A, B}, GMIN in {X0, bg}, GCASE in {i, ii} (eps0 <= X0/2).
 Cases are tested WITHOUT their defining inequality (a superset); each test must pass."""
import sys, os
_a = sys.argv[:]; sys.argv = ["x", "build"]
import sympy as sp, flint
import ksp_core_sym as CS
SY = (CS.a, CS.c, CS.W, CS.G, CS.V1, CS.V2, CS.TH, CS.RB)
_K = flint.fmpq_mpoly_ctx
CTX = _K.get(("A", "N1", "E", "F", "C", "B", "Ev", "S0", "S1", "w"), "lex"); A_, N1, E_, F_, C_, B_, Ev, S0, S1, w = CTX.gens()
C1x = _K.get(("a", "c", "W", "G", "V1", "V2"), "lex")
MODE = _a[1]; CH = (int(_a[2]), int(_a[3])) if len(_a) > 3 else (0, 1)
n1, av, cv, b = 1 + N1, 1 + A_, 1 + C_, 1 + B_
if os.environ.get("BMIN2"): b = 2 + B_     # case A at level >= 2 needs b >= 2 (eps0 <= X0/2 - 2 there)
PPP = 2 + 2 * E_ + F_; P = (n1 + 1) * PPP; p_ = n1 * PPP + E_; q_ = PPP - 1 - E_
os.environ["JPAR"] = "even"; os.environ["TPAR"] = "even"; JODD = False; TODD = True; TOD_ = False
q2 = flint.fmpq(1, 2); q3 = flint.fmpq(1, 3)
LVL = os.environ.get("LVL", "g"); CASEE = os.environ.get("CASEE", "A"); GMIN = os.environ.get("GMIN", "X0"); GCASE = os.environ.get("GCASE", "i")
CASEID = f"{LVL}{CASEE}{GMIN}{GCASE}{os.environ.get('BPAR', '')}{'b2' if os.environ.get('BMIN2') else ''}"
if LVL == "0":
    X0 = 2 + S1; Z0 = 1 + S1; e0 = 1 + 0 * w; g0 = 1 + 0 * w; ex0 = (X0 - e0 + 1) / 4
else:   # odd length >= 3 (superset: any odd-length path), eps0 = 1 + Ev <= X0/2
    if GCASE == "i": Uu = flint.fmpq(2, 3) * Ev + S0; Vv = S1
    else: Uu = S0; Vv = 2 * (Ev - flint.fmpq(3, 2) * S0) + S1 if False else None
    if GCASE == "ii": Ev_ = flint.fmpq(3, 2) * S0 + Ev; Uu = S0; Vv = 2 * Ev + S1
    else: Ev_ = Ev
    X0 = 2 + 3 * Uu + Vv; Z0 = 1 + Uu + Vv
    e0 = 1 + Ev_; g0 = (e0 + 3) / 2; ex0 = (X0 - e0 + 1) / 4
if LVL == "g" and CASEE == "B" and os.environ.get("BPAR") in ("R1", "R2"):   # case B, gamma = (b+1) gamma0, with the joint relation extra0 >= (X0-eps0+1)/4 + KJ (eps0 - gamma0)
    KJ = flint.fmpq(int(os.environ.get("KJ", "2")), 1)
    if os.environ["BPAR"] == "R1":   # gamma0 >= eps0: worst gamma0 = eps0
        e0 = 1 + Ev; g0 = e0; X0 = (b + 1) * e0 + b + 1 + S0; Z0 = (X0 + 1) / 3; ex0 = (X0 - e0 + 1) / 4
    else:                             # (eps0+3)/2 <= gamma0 <= eps0: eps0 = 3 + 2 Dv + Er, gamma0 = eps0 - Dv   (Dv = Ev, Er = S1)
        e0 = 3 + 2 * Ev + S1; g0 = e0 - Ev; X0 = (b + 1) * e0 + b + 1 + S0; Z0 = (X0 + 1) / 3; ex0 = (X0 - e0 + 1) / 4 + KJ * (e0 - g0)
elif LVL == "g" and CASEE == "B" and os.environ.get("BPAR"):   # case B region built in: X0 >= (b+1) eps0 + b + 1 (Z0 is not used in case B)
    e0 = 1 + Ev; X0 = (b + 1) * e0 + b + 1 + S0; Z0 = (X0 + 1) / 3; g0 = (e0 + 3) / 2; ex0 = (X0 - e0 + 1) / 4
X = (b + 1) * X0 + b; Z = (b + 1) * Z0
if CASEE == "A": Gp = X0; extra = b * Z0
else: Gp = (b + 1) * e0 + b; extra = (b + 1) * ex0 + b
GAM = X0 if GMIN == "X0" else ((X0 + 2 * b + 3) / 2 if GMIN == "Abg" else (b + 1) * g0)   # Abg: case A with gamma = (b+1)gamma0 >= (b+1)((X0-b)/(b+1) + 3)/2
XP = X
suf = p_ + (cv + 1) * q_; tierj = av * P * (cv + 1)
Wd = (av + 1) * P * ((cv + 1) * (X - Gp) + extra) + tierj + suf - 1 + w
SIMS = [(P, p_, -q_), (P, -q_, p_)]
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
    a1 = lin((g[0], d[0])) if g[0] != 0 else lin(); a2 = lin((g[1], d[1])) if g[1] != 0 else lin()
    out = []; c12 = sgn(lin((1, a1), (-1, a2)))
    orders = [(0, 1)] if c12 is not None and c12 >= 0 else ([(1, 0)] if c12 is not None else [(0, 1), (1, 0)])
    for i, k in orders:
        si = g[i] if g[i] != 0 else 1
        bigax = (si > 0) != TODD
        if bigax: return None
        Mi, mk = (a1, a2) if i == 0 else (a2, a1)
        mixed = g[0] * g[1] < 0
        out.append(lin((X - Gp, Mi), (X - GAM, mk)) if mixed else lin((X - Gp, Mi), (X - Gp, mk)))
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
    import pickle; pickle.dump(REC, open(f"{os.environ.get('OUT', 'out')}/d3rec_{MODE}_kU_{os.environ.get('LAST', '0')}_{os.environ.get('FORM', '4')}_{os.environ.get('JPAR', '-')}{os.environ.get('TPAR', '')}_{os.environ.get('DOM', '-').replace(':', '-')}{os.environ.get('GCASE', '')}_{CASEID}_{os.environ.get('PARAM', 'new')}{'J1' if os.environ.get('J1') else ''}{'J3' if os.environ.get('J3') else ''}_{CH[0]}_{CH[1]}{os.environ.get('TAG', '')}{'_b2' if os.environ.get('BND') == '2' else ''}{'_cpl' if os.environ.get('ROWS') == 'coupled' else ''}.pkl", "wb"))
