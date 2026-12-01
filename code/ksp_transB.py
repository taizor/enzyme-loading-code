"""(B) for kind (b) by transport (ksp_transport.py): for every word S on the suffix and every l in the box of Lemma 140,
   l . D_S(x) / l_lead = x_lead + r1 x_oth + x_2 r'  with r' in [-A, B] (U block) or [-B, A] (K block), |r1| <= rho,
   A, B from the invariant at t = L-1: (L-1 even) A = D(X-1)+k, B = D X + k; (L-1 odd) A = D X + k, B = D(X-1)+k,  X = X_{L-1},
   D = 1 + 2(a+1)X'/(W+1), rho = X_j D/(W+1), k = P (D [j even] + 2 rho) (>= kappa_{L-1}).
Suffix of >= 3 tiers (parametrization of ksp_core_d1b.py).  Exact coefficient tests after clearing (W+1)^2; domain cascade.
Usage: JPAR=.. TPAR=.. ksp_transB.py"""
from prefix_loader import prefix_src
import sys, os
_a = sys.argv[:]
os.environ.setdefault("D4", "1")
src = prefix_src("ksp_core_d1b.py", "def parts(e):")
sys.argv = ["x", "1,1", "1"]
import ksp_risej_dec2 as Dm
B_ = Dm.B
DOMS = os.environ.get("DOMS", "K3odd,K3even,Blast,Bj,Bj1x,B0x").split(",")
JODD = os.environ.get("JPAR") == "odd"; TODD = os.environ.get("TPAR") == "odd"; Lm1even = not TODD   # T = len(ns) = L+1: L-1 even <=> T even  (fixed Nov 18; was TODD)
results = {}; PR = {}
for dn in DOMS:
    if dn == "K3odd" and not TODD: continue
    if dn == "K3even" and TODD: continue
    g = {}; os.environ["DOM"] = dn; sys.argv = ["ksp_core_d1b.py", "gen", "0", "1"]; exec(src, g)
    av, cv, Wd, XP, P, XL, jo, CTX = g["av"], g["cv"], g["Wd"], g["XP"], g["P"], g["XL"], g["jo"], g["CTX"]
    pos = lambda q: q.is_zero() or min(q.coeffs()) >= 0
    W1 = Wd + 1; Xj = (av + 1) * XP + jo * av
    # scaled by (W+1): Dn = D (W+1), rn = rho (W+1)^2 = Xj Dn
    Dn = W1 + 2 * (av + 1) * XP; rn = Xj * Dn
    # k (W+1)^2 = P ( Dn (W+1) [j even] + 2 rn )
    kn = P * (Dn * W1 * (0 if (JODD or os.environ.get('KEVEN0')) else 1) + 2 * rn)   # KEVEN0: base step (BASE=1 in ksp_transport.py)
    # A, B times (W+1)^2
    if Lm1even: An = Dn * W1 * (XL - 1) + kn; Bn = Dn * W1 * XL + kn
    else: An = Dn * W1 * XL + kn; Bn = Dn * W1 * (XL - 1) + kn
    # NONALT: words with >= 1 non-carrier letter: interval shrunk by S = (D(X_j-1)-1) m on both sides (defect lemma),
    # m >= min(P'', 2(n1+1)) >= ab/(a+b): everything multiplied by (a+b), shrink term (Dn(Xj-1)-W1) W1 ab
    NA = bool(os.environ.get('NONALT'))
    if NA:
        ma = g["PPP"] * int(os.environ.get('MAF', '1')); mb = 2 * (g["n1"] + 1); MS = ma + mb; Sn = (Dn * (Xj - 1) - W1) * W1 * ma * mb
        if os.environ.get('MREG') in ('a', 'b'):    # region split: m >= P'' (region a: P'' <= 2(n1+1)) or m >= 2(n1+1) (region b)
            # first defect on tier j+1: S >= (D(X_j-1) - [j even]) P'' ; on a later tier f: S >= D(X_j-1) P/(n_f+1) - prod_{k>f}(n_k+1)
            #   >= 2 (D(X_j-1)(n1+1) - 1)   (P/(n_f+1) >= 2(n1+1)).  S >= min of the two; test each.
            MS = 1
            if os.environ['MREG'] == 'a': Sn = (Dn * (Xj - 1) - W1 * (0 if JODD else 1)) * W1 * ma
            else: Sn = 2 * (Dn * (Xj - 1) * (g["n1"] + 1) - W1) * W1   # MAF=2 (kind c, n1 >= 2): m_c >= min(2 P'', 2(n1+1))
    ok = {}
    for ci, ents in enumerate(B_.GEN2F):
        col = [0] * 9
        for jj, f in ents: col[jj] = f(cv, Wd)
        isc = any(not (isinstance(x, int) and x == 0) for x in col[6:])
        if isc != (os.environ.get('KIND', 'b') == 'c'): continue     # KIND=c: U/K blocks of the kind-(c) columns (non-alternating C0 words)
        for U in (True, False):
            xb = col[0:3] if U else col[3:6]
            if all(isinstance(e, int) and e == 0 for e in xb): continue
            lead, oth, x2 = (xb[0], xb[1], xb[2]) if U else (xb[1], xb[0], xb[2])
            lo_, hi_ = (-An, Bn) if U else (-Bn, An)
            good = True
            for so in (1, -1):              # r1 = so * rho
                for end in (lo_, hi_):      # r' endpoint (times (W+1)^2)
                    if NA: e = MS * (W1 * W1 * lead + so * rn * oth) + x2 * (MS * end + (Sn if end is lo_ else -Sn))
                    else: e = W1 * W1 * lead + so * rn * oth + x2 * end
                    if not pos(e):
                        good = False
                        if os.environ.get('PROBE'):
                            import random; random.seed(2); nv = len(CTX.gens()); mn = None; arg = None
                            for _ in range(400):
                                pt = [random.choice([0, 0, 1, 2, 5, 20, 100]) for _ in range(nv)]; val = int(e(*pt))
                                if mn is None or val < mn: mn, arg = val, pt
                            PR.setdefault((ci, U), {})[dn] = (mn, arg)
            ok[(ci, U)] = good
    results[dn] = ok
    print(dn, sum(ok.values()), "of", len(ok), flush=True)
keys = next(iter(results.values())).keys()
bad = [k for k in keys if not any(r.get(k) for r in results.values())]
print(f"JPAR {os.environ.get('JPAR')} TPAR {os.environ.get('TPAR')}: kind (b) by transport: {len(keys)} (column, block) cases, failing on every domain: {len(bad)} {bad[:8]}")
if os.environ.get('PROBE'):
    for k in bad: print('  probe', k, {d: v for d, v in PR.get(k, {}).items()})
