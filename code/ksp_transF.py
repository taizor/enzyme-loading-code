"""(B) final check for kinds (b), (c) by transport, with the LARGEST suffix tier f exposed (Lemma 142 + defect lemma).
Suffix tiers j+1..L-1 = S1 (product Q1, X-offset e1, 0 <= e1 <= Q1-1), tier f (b = n_f = max of the suffix), S2 (Q2, e2).
   X_j = (a+1) X' + [j odd] a,  X_{f-1} = Q1 X_j + e1,  X_f = (b+1) X_{f-1} + [f odd] b,  X_{L-1} = Q2 X_f + e2,  P = Q1 (b+1) Q2.
Box: D = 1 + 2(a+1)X'/(W+1), rho = X_j D/(W+1), kappa_{L-1} <= 2 P rho (j odd: Lemma 140 box; j even: base step BASE=1).
Interval at L-1 (U block) for words with a non-carrier letter: invariant shrunk by S >= (D(X_j-1) - SIG) Q1 Q2   (m = P/(b+1)).
Domains (lower bounds for W+1, all valid for W >= W*):
   Bf:    beta_f >= b Q2 (Pi_f (c+2) + d_f c),  Pi_f = Pi_j (a+1) Q1,  d_f = X_{f-1} - Pi_f + [f odd]   (rule form of tier f)
   Blast: c X_{L-1}.
Prefix as in ksp_core_d1b.py: X' = (n0+1) PI0 + S0, Pi_j = (n0+1) PI0 (J1: X' = Pi_1 = n0 + 1).
Variables: A, N0, S0, S1, E1, G1, B, E2, G2, C, w.   Q1 = 1 + E1 + G1, e1 = E1; Q2 = 1 + E2 + G2, e2 = E2.
Usage: JPAR=odd|even FPAR=odd|even TPAR=odd|even KIND=b|c SIG=0|1 [J1=1] ksp_transF.py"""
import sys, os
sys.argv = ["x", "1,1", "1"]
import flint
import ksp_risej_dec2 as Dm
B_ = Dm.B
CTX = flint.fmpz_mpoly_ctx.get(("A", "N0", "S0", "S1", "E1", "G1", "B", "E2", "G2", "C", "w"), "lex")
A_, N0, S0, S1, E1, G1, Bv, E2, G2, C_, w = CTX.gens()
JODD = os.environ.get("JPAR") == "odd"; FODD = os.environ.get("FPAR") == "odd"; Lm1odd = os.environ.get("TPAR") == "odd"
KIND = os.environ.get("KIND", "b"); SIG = int(os.environ.get("SIG", "1"))
av, bv, cv, n0 = 1 + A_, 1 + Bv, 1 + C_, 1 + N0
PI0 = 1 + S0 + S1; XP = (n0 + 1) * PI0 + S0; PIj = (n0 + 1) * PI0
if os.environ.get("J1"): XP = n0 + 1 + 0 * S0; PIj = n0 + 1 + 0 * S0
Q1 = 1 + E1 + G1; e1 = E1; Q2 = 1 + E2 + G2; e2 = E2
Xj = (av + 1) * XP + (av if JODD else 0)
Xf1 = Q1 * Xj + e1; Xf = (bv + 1) * Xf1 + (bv if FODD else 0); XL = Q2 * Xf + e2; P = Q1 * (bv + 1) * Q2
PIf = PIj * (av + 1) * Q1; df = Xf1 - PIf + (1 if FODD else 0)
DOMS = {"Bf": bv * Q2 * (PIf * (cv + 2) + df * cv), "Blast": cv * XL}
pos = lambda q: q.is_zero() or min(q.coeffs()) >= 0
results = {}; PR = {}
for dn in os.environ.get("DOMS", "Bf,Blast").split(","):
    W1 = DOMS[dn] + w; Wd = W1 - 1
    Dn = W1 + 2 * (av + 1) * XP; rn = Xj * Dn; kn = P * 2 * rn
    if not Lm1odd: An = Dn * W1 * (XL - 1) + kn; Bn = Dn * W1 * XL + kn
    else: An = Dn * W1 * XL + kn; Bn = Dn * W1 * (XL - 1) + kn
    Sn = (Dn * (Xj - 1) - SIG * W1) * W1 * Q1 * Q2
    ok = {}
    for ci, ents in enumerate(B_.GEN2F):
        col = [0] * 9
        for jj, f in ents: col[jj] = f(cv, Wd)
        isc = any(not (isinstance(x, int) and x == 0) for x in col[6:])
        if isc != (KIND == "c"): continue
        for U in (True, False):
            xb = col[0:3] if U else col[3:6]
            if all(isinstance(e, int) and e == 0 for e in xb): continue
            lead, oth, x2 = (xb[0], xb[1], xb[2]) if U else (xb[1], xb[0], xb[2])
            good = True
            for so in (1, -1):
                for k_, end in enumerate((-An if U else -Bn, Bn if U else An)):
                    e = W1 * W1 * lead + so * rn * oth + x2 * (end + (Sn if k_ == 0 else -Sn))
                    if not pos(e):
                        good = False
                        if os.environ.get("PROBE"):
                            import random; random.seed(3); mn = None; arg = None
                            for _ in range(600):
                                pt = [random.choice([0, 0, 1, 2, 5, 20, 100]) for _ in range(11)]; val = int(e(*pt))
                                if mn is None or val < mn: mn, arg = val, pt
                            PR.setdefault((ci, U), {})[dn] = (mn, arg)
            ok[(ci, U)] = good
    results[dn] = ok
    print(dn, sum(ok.values()), "of", len(ok), flush=True)
keys = next(iter(results.values())).keys()
bad = [k for k in keys if not any(r.get(k) for r in results.values())]
print(f"JPAR {os.environ.get('JPAR')} FPAR {os.environ.get('FPAR')} TPAR {os.environ.get('TPAR')} KIND {KIND} SIG {SIG} J1 {bool(os.environ.get('J1'))}: "
      f"{len(keys)} (column, block) cases, failing on every domain: {len(bad)} {bad[:8]}")
for k in bad:
    if k in PR: print("  probe", k, PR[k])
