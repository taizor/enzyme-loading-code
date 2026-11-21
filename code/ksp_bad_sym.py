"""The 48 tails of the class rising at L-2 whose U row alone fails (C1) (kinds C0+C1 x C0 x C0+FC and mirror; all have
s_U = (u_1, u_2) with u_1, u_2 > 0, and K and P rows).  Proof by the kind of the last non-carrier letter of the prefix
(Proposition 81 at the cut L-3):
 (X) dead words (last non-carrier X, or first letter X, with carriers above): K and P rows are not seen, the U ratio lies
     in the set D_{L-3} of dead words, and by the dead-word lemma (ksp_hdead.py)
        h^D_t(+-(M, m)) <= (X_t - 1 - [t odd]) M   for M >= m >= 0,
     so the condition is  s_f >= (X' - 1 - [T odd]) max(u_1, u_2).
 (E) alive words (last non-carrier enters K: C1 or a first C0; or P: FC or a first FC): the bound of Theorem 100 at the
     cut L-3:  value >= s_f - h_{L-3}(-s_U) + E_K - |s_c|,  E_K = k_1 (W - m - 1) - |k_2| (m + 1) >= 0, k_1 >= 0,
     m = 2 Pi' - 2 <= 2z/(kappa(a+1)) - 2,  h_{L-3}(-s_U) <= X' M (minus M on the smaller side);  same for the P row.
All conditions are linear and decreasing in (X', Z') and are tested by ksp_uvert3_sym.test_vertex (forms L-2, L-1, L as
constraints, domains, splits), for even and odd T.   Usage: ksp_bad_sym.py"""
import sys, pickle
sys.argv = ["x"]
import ksp_fl as F, ksp_uvert3_sym as M
a, b, c, W = F.a, F.b, F.c, F.W
z = W + 1; ka = b * (c + 2) * (a + 1); km = 2 * z - 2 * ka                  # ka * m-bar
def dead_bound(odd):
    def bf(u1, u2, small_plus):
        # u = -s_U = -(s1, s2) with s1, s2 > 0: same-sign direction; M = max(s1, s2); bound (X' - 1 - odd) M
        s1, s2 = -u1, -u2; o = F.sgn(s1 - s2, M.D)
        Ms = [s1] if o in (1, 0) else [s2] if o == -1 else [s1, s2]
        return [(m_, 0 * a, -(1 + odd) * m_) for m_ in Ms]
    return bf
def alive_rows(r):
    out = []
    for sc, k1, k2 in ((r[3], r[4], r[5]), (r[6], r[8], r[7])):
        if sc.is_zero() and k1.is_zero() and k2.is_zero(): continue
        out.append((sc, k1, k2))
    return out
if __name__ == "__main__":
    tails = F.load(); bad = sorted(pickle.load(open("ksp_rise2_num.pkl", "rb"))["bad"]); res = {}; allok = True
    for t in bad:
        nm, kd, r = tails[t]; rep = []
        for even in (True, False):
            sgs = [F.sgn(e, M.D0) for e in r[1:3]]
            if sgs != [1, 1]: rep.append("U row not positive"); allok = False; continue
            x_ = M.test_vertex(r[:3], even, dead_bound(0 if even else 1))
            # (E): for each row, the polynomials ka*(s_f + E - s3*s_c) with E as in Theorem 100, bounds scaled by ka
            e_ok = []
            for sc, k1, k2 in alive_rows(r):
                if not F.pos(k1, M.D0): e_ok.append(None); continue
                sfl = []
                for s2 in (1, -1):
                    E1 = k1 * (ka * W - km - ka) - s2 * k2 * (km + ka)        # ka * E
                    if not F.pos(E1, M.D0): sfl = None; break
                    sfl += [ka * r[0] + E1 - s3 * ka * sc for s3 in (1, -1)]
                e_ok.append(None if sfl is None else M.test_vertex(r[:3], even, None, (sfl, ka)))
            ok = bool(x_) and all(e_ok)
            allok &= ok; rep.append(f"{'even' if even else 'odd'}: X {x_} | E {e_ok}")
        res[t] = rep; print(nm[0], " || ".join(rep), flush=True)
    pickle.dump(res, open("ksp_bad_sym.pkl", "wb")); print("ALL PASS" if allok else "SOME FAIL")
