"""Decoupled criterion for the 52,877 tails of the class that rises at L-2 (ksp_alltails2.pkl), by the coefficient test
in four variables.  Prefix = single-variable letters on tiers 0..L-3;  Pi' = Pi_{L-2}, beta_{L-3} = X' x + Z' z
(X' >= Pi', X' + Z' = 2 Pi' - 1, valid for every T >= 4, also T = 4 where L - 3 = 0).
 Domain.  Q_{L-1}(W) >= 0 reads b beta_{L-2} <= z(z - b), and beta_{L-2} = (a+1) beta_{L-3} + a c_{L-2} with c_{L-2} >= z,
   beta_{L-3} >= ((c+2) Pi' - 1) z (x >= (c+1) z).  Hence  Pi' <= z/(kappa (a+1))  and, with Pi' >= 2,  W + 1 >= 2 kappa (a+1),
   kappa = b(c+2).  Substitution a = 1+A, b = 1+B, c = 1+C, W = 2 kappa (a+1) - 1 + w.
 (C2)/(C3).  Lemma 93 at the cut L-3 (Pi' in place of Pi):  K part 0, or c = 0 and D = positive multiple of e_1, or |c| = 1,
   D_1 >= W - 2 Pi' + 2, |D_2| <= theta D_1.  With Pi' <= P = z/(kappa(a+1)):  W - 2P + 2 = Dn/(kappa(a+1)),
   Dn = kappa(a+1)(W+2) - 2(W+1);  1 + rho_0 = kappa(a+1) W/Dn;  e^t <= 1/(1-t) gives
   theta <= kappa(a+1)W * kappa(a+1) W^2/(Dn E) - 1,  E = kappa(a+1) W^2 - 6(W+1).
   Test:  k1 >= 0  and  k1 Dn E -+ k2 (kappa^2 (a+1)^2 W^3 - Dn E) -+ kappa(a+1) E s_c >= 0  (all four signs).
   P rows read as (s_p, p_2, p_1).
 (C1) crude.  h_{L-3}(u) <= X' max|u_i| + Z' min|u_i|  (Lemma 82's claim, exchange symmetry, proof of Proposition 96),
   (X', Z') in {X' >= Z' + 1, Z' >= 0, X' x + Z' z <= K'}, K' = z(z - b(a+1))/(b(a+1))  (from Q_{L-1} >= 0);
   decreasing objective -> vertices V1 = (K'/x, 0) and V2 = ((K' + z)/(x+z), (K' - x)/(x+z)).
   Test: s_f - X' m_1 - Z' m_2 >= 0 at V1, V2 for (m_1, m_2) = (|u_1|, |u_2|) and (|u_2|, |u_1|); a u_i of unknown sign
   is tested with both signs.
Writes ksp_rise2_sym.pkl {"fail": {index: tags}}.  Usage: ksp_rise2_sym.py"""
import pickle, collections, time
import ksp_fl as F
a, b, c, W = F.a, F.b, F.c, F.W
kap = b * (c + 2); W0 = 2 * kap * (a + 1); D = F.domain(W0)
z = W + 1; x = (c + 1) * (W + 2) - 1; ka = kap * (a + 1)
Dn = ka * (W + 2) - 2 * (W + 1); E = ka * W * W - 6 * (W + 1); TH = ka * ka * W ** 3 - Dn * E
Kp_num = z * (z - b * (a + 1)); den1 = b * (a + 1) * x; den2 = b * (a + 1) * (x + z)
VERT = [(Kp_num, 0 * a, den1), (Kp_num + b * (a + 1) * z, Kp_num - b * (a + 1) * x, den2)]
def kp_ok(sc, k1, k2):
    if sc.is_zero() and k1.is_zero() and k2.is_zero(): return True
    if not F.pos(k1, D): return False
    return all(F.pos(k1 * Dn * E - s2 * k2 * TH - s3 * ka * E * sc, D) for s2 in ((1, -1) if not k2.is_zero() else (1,)) for s3 in ((1, -1) if not sc.is_zero() else (1,)))
def u_ok(sf, u1, u2):
    if u1.is_zero() and u2.is_zero(): return F.pos(sf, D)
    opts = []
    for u in (u1, u2):
        s = F.sgn(u, D); opts.append([u] if s == 1 else [-u] if s == -1 else [0 * u] if s == 0 else [u, -u])
    for m1s, m2s in ((opts[0], opts[1]), (opts[1], opts[0])):
        for m1 in m1s:
            for m2 in m2s:
                for Xn, Zn, den in VERT:
                    if not F.pos(den * sf - Xn * m1 - Zn * m2, D): return False
    return True
if __name__ == "__main__":
    t0 = time.time()
    for nm_, p in (("Dn", Dn), ("E", E), ("TH", TH), ("V2 Z >= 0", VERT[1][1]), ("W+1 >= 3P", (W + 1) * ka - 3 * z)):
        print(f"domain check {nm_} > 0: {F.sgn(p, D)}", flush=True)
    tails = F.load(); print(len(tails), "tails loaded", f"({time.time() - t0:.0f}s)", flush=True)
    cacheU, cacheK = {}, {}; fail = {}; cnt = collections.Counter()
    for i, (names, kinds, r) in enumerate(tails):
        ku = tuple(str(e) for e in r[:3])
        if ku not in cacheU: cacheU[ku] = u_ok(r[0], r[1], r[2])
        tags = []
        if not cacheU[ku]: tags.append("C1")
        for nm_, row in (("C2", (r[3], r[4], r[5])), ("C3", (r[6], r[8], r[7]))):
            kk = tuple(str(e) for e in row)
            if kk not in cacheK: cacheK[kk] = kp_ok(*row)
            if not cacheK[kk]: tags.append(nm_)
        if tags: fail[i] = tags; cnt[(kinds, tuple(tags))] += 1
        if (i + 1) % 5000 == 0: print(i + 1, f"{time.time() - t0:.0f}s", len(fail), "fail;", len(cacheU), "U parts,", len(cacheK), "K/P rows", flush=True)
    print(f"done: {len(tails)} tails, {len(cacheU)} distinct U parts, {len(cacheK)} distinct K/P rows; criterion fails for {len(fail)} ({time.time() - t0:.0f}s)")
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]): print("   ", k, v)
    pickle.dump({"fail": fail}, open("ksp_rise2_sym.pkl", "wb"))
