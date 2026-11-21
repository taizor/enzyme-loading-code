"""Entering letters for the second essential tail II' of the first family (Proposition 92's missing half), by the two
remedies of HANDOFF 3cv.  Works in mirror coordinates, where II' has s_U = (-A, B) = -(b+1)(x'', -z''), A > B > 0.

 Domain (remedy 1).  For T >= 4 the coefficients X, Z of beta_{L-2} = X x + Z z satisfy X + Z = 2 Pi - 1 and X >= Pi + 1,
   Pi = Pi_{L-1} >= 4, so X >= 5 and X + Z >= 7; with x >= z this gives X x + Z z >= 5x + 2z, and Q_{L-1}(W) >= 0, i.e.
   b (X x + Z z) <= z (z - b), gives  z >= b(5c + 8)  (since x = (c+1) z + c).  Coefficient test with
   b = 1 + B, c = 1 + C, W = b(5c + 8) - 1 + w.
 Region of (X, Z):  R' = {X >= 5, Z >= 0, b (X x + Z z) <= z (z - b)} (X + Z >= 7 is used only for the domain), a
   triangle with vertices (5, 0), (X1, 0), X1 = z (z - b)/(b x), and (5, Z1), Z1 = (z (z - b) - 5 b x)/(b z) >= 0.
   Every function below is linear and decreasing in X and Z, so its minimum on R' is at (X1, 0) or (5, Z1).
 U part:  s_f + s_U.Y >= s_f - h_{L-2}(A, -B) >= s_f - (X A + Z B)        (claim of Lemma 82 for (A, B), A >= B >= 0).
 Row entered by the letter (remedy 2), say P (entering letter FC on a middle tier t, or a first letter FC):
   P term = s_p' + Lam s_P.(y_t + W e_2),  y_t in H_{t-1} (in H_0 for a first letter),  |s_p'| <= |s_p| + Lam |s_P|_1.
   s_P.y_t >= -h_{t-1}(-s_P).  For II' (mirror) s_P = (W+b+1)(-q, z''), q = bc + b + 2c + 1 < z'', so
   -s_P = (W+b+1)(q, -z'') and, by the symmetry of H under the exchange of the two U coordinates and the claim of
   Lemma 82 for (z'', q):  h_{t-1}(-s_P) <= (W+b+1)(X_{t-1} z'' + Z_{t-1} q) <= (W+b+1)(X z'' + Z q)
   (the coefficients of beta_t increase with t).  Hence P term >= Lam E_P - |s_p| with
       E_P(X, Z) = W p_2 - (W+b+1)(X z'' + Z q) - |s_P|_1,
   and if E_P >= 0 on R', also >= E_P - |s_p| (Lam >= 1).  Test: E_P >= 0 and s_f - (X A + Z B) + E_P - |s_p| >= 0 on R'.
 Row K (letters C1 or a first letter C0): the bound of Theorem 100 with m = 2 Pi - 2 <= 2(W+1)/kappa - 2, on the
   smaller domain:  E_K = k_1 (W - m - 1) - |k_2| (m + 1) >= 0 and s_f - (X A + Z B) + E_K - |s_c| >= 0 on R'.
 (X) letters: the test of Theorem 100 on the new domain (also Proposition 92).
Usage: ksp_iip_E.py"""
import pickle, sympy as sp
import ksp_uhull as H
W, b, c = H.W_, H.b_, H.c_; B, C, w = sp.symbols("B C w", nonnegative=True)
sub = {b: 1 + B, c: 1 + C}; sub[W] = (b * (5 * c + 8) - 1).subs(sub) + w
def sgn(e):
    p = sp.expand(sp.expand(e).subs(sub, simultaneous=True))
    if p == 0: return 0
    cs = sp.Poly(p, B, C, w).coeffs()
    return 1 if all(v > 0 for v in cs) else -1 if all(v < 0 for v in cs) else None
pos = lambda e: sgn(e) in (0, 1)
z = W + 1; x = (c + 1) * (W + 2) - 1; kap = b * (c + 2); perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]
# vertices of R' (X, Z) = (num_X/den, num_Z/den)
VERT = [(z * (z - b), 0, b * x), (5 * b * z, z * (z - b) - 5 * b * x, b * z)]
def report(name, ok): print(f"  {name}: {'pass' if ok else 'FAIL'}", flush=True); return ok
def test(r, entered_row="P", zpp=None, q=None):
    sf, A, Bq = r[0], -r[1], r[2]
    ok = report("form A > B > 0", pos(A - Bq) and pos(Bq))
    ok &= report("(X) s_f >= 0", pos(sf))
    ok &= report("(X) vertex x", pos(sf * (b + 1) * x - A * (z * z - b * x)))
    ok &= report("(X) vertex z", pos(sf * (b + 1) * z - Bq * (z * z - b * x)))
    ok &= report("domain: Z1 >= 0, so R'' = {X >= 5, Z >= 0, b(Xx + Zz) <= z(z - b)} is the triangle (5,0), (X1,0), (5,Z1)", pos(z * (z - b) - 5 * b * x))
    rows = {"K": (r[3], r[4], r[5]), "P": (r[6], r[8], r[7])}       # (s, main, other): main = coordinate that gets W
    for nm, (s, k1, k2) in rows.items():
        if nm == entered_row and zpp is not None:
            # remedy 2: k1 = (W+b+1) z'', k2 = -(W+b+1) q
            assert sp.expand(k1 - (W + b + 1) * zpp) == 0 and sp.expand(k2 + (W + b + 1) * q) == 0
            ok &= report(f"{nm}: q <= z''", pos(zpp - q) and pos(q))
            l1 = k1 - k2                                       # |s_P|_1 (k1 > 0 > k2)
            for (Xn, Zn, den) in VERT:
                EP = den * (W * k1 - l1) - (W + b + 1) * (Xn * zpp + Zn * q)          # den * E_P
                ok &= report(f"{nm}: E >= 0 at vertex", pos(EP))
                for s3 in (1, -1):
                    ok &= report(f"{nm}: total at vertex, sign {s3}", pos(den * (sf - s3 * s) + EP - (Xn * A + Zn * Bq)))
        else:
            mk = 2 * (W + 1) - 2 * kap                       # kappa * m-bar
            ok &= report(f"{nm}: k1 >= 0", pos(k1))
            for s2 in (1, -1):
                E1 = k1 * (kap * W - mk - kap) - s2 * k2 * (mk + kap)       # kappa * E
                ok &= report(f"{nm}: E >= 0 (sign {s2})", pos(E1))
                for (Xn, Zn, den) in VERT:
                    for s3 in (1, -1):
                        ok &= report(f"{nm}: total at vertex (signs {s2},{s3})", pos(den * (kap * sf + E1 - s3 * kap * s) - kap * (Xn * A + Zn * Bq)))
    return ok
if __name__ == "__main__":
    for rn, ln, k, r in pickle.load(open("ksp_alltails.pkl", "rb")):
        if rn == "C0+C1:10/01/00" and ln == "C0+FC:10/01": IIp = r
    Sr = [IIp[p] for p in perm]
    e = b * (c + 1); zpp = z - e; xpp = x + e; q = b * c + b + 2 * c + 1
    assert sp.expand(Sr[0] - (W + b + 1) * zpp) == 0 and sp.expand(Sr[1] + (b + 1) * xpp) == 0 and sp.expand(Sr[2] - (b + 1) * zpp) == 0
    print("II' in mirror coordinates, domain W + 1 >= b(5c + 8):")
    ok = test(Sr, "P", zpp, q)
    print("II' entering letters and X letters:", "ALL PASS" if ok else "SOME FAIL")
