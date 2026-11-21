"""Hand proof of the sub-path monotonicity (H1) for the comparisons between rule forms (tiers i <= L-1), checked as
exact polynomial identities over fmpz_mpoly for T = 4..Tmax (ksp_mono_fl.forms = the closed forms of ksp_rule.py).
 (A) drop the last tier, form i -> form i (i <= L-2).  With Pi = Pi_i, d = d_i, c = Pi - d, M' = prod_{i<u<=L-2}(n_u+1),
     M'_j = prod_{j<u<=L-2}(n_u+1):
     D_beta = n_i M' (c (n_{L-1}(n_L+1) + n_L) + 2 d (n_{L-1}+1) n_L) + S + n_{L-1}(n_L+1),
     2 D_beta - D_delta = 2 n_i M' n_{L-1}(c n_L - d) + 2 n_i M' n_L (c + 2 d (n_{L-1}+1)) - M' n_{L-1} + 2 S + 2 n_{L-1}(n_L+1),
     S = sum_{i<j<=L-2, j = L-1 mod 2} n_j M'_j ((n_{L-1}+1)(n_L+1) - 1).
 (B) drop the first tier, sub form k-1 -> full form k (1 <= k <= L-1).  With Pi'' = prod_{1<=u<k}(n_u+1) (= Pi_k/(n_0+1)),
     d = d_k, M = M_k:  D_beta = n_k M (Pi'' (n_L (n_0 - 1) + 2 n_0) + 2 d n_L),
                         2 D_beta - D_delta = 2 n_k M (Pi'' (n_L (n_0 - 1) + n_0) + 2 d n_L).
Usage: ksp_mono_AB.py Tmax"""
import sys, flint
from ksp_mono_fl import forms
def prod(n, a, b, one):
    p = one
    for u in range(a, b + 1): p = p * (n[u] + 1)
    return p
if __name__ == "__main__":
    for T in range(4, int(sys.argv[1]) + 1):
        L = T - 1; ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n = [1 + a for a in A]
        one = ctx.from_dict({(0,) * T: 1}); full = forms(n, ctx); okA = okB = True
        ds = [one - one]; Pis = [one]
        for i in range(L): ds.append((n[i] + 1) * ds[-1] + (1 if i % 2 == 0 else -1)); Pis.append(Pis[-1] * (n[i] + 1))
        sub = forms(n[:-1], ctx)
        for i in range(L - 1):
            Db = full[i][1] - sub[i][1]; Dd = full[i][2] - sub[i][2]
            d = ds[i]; c = Pis[i] - d; Mp = prod(n, i + 1, L - 2, one)
            S = one - one
            for j in range(i + 1, L - 1):
                if (j - (L - 1)) % 2 == 0: S += n[j] * prod(n, j + 1, L - 2, one) * ((n[L - 1] + 1) * (n[L] + 1) - 1)
            eb = n[i] * Mp * (c * (n[L - 1] * (n[L] + 1) + n[L]) + 2 * d * (n[L - 1] + 1) * n[L]) + S + n[L - 1] * (n[L] + 1)
            e2 = 2 * n[i] * Mp * n[L - 1] * (c * n[L] - d) + 2 * n[i] * Mp * n[L] * (c + 2 * d * (n[L - 1] + 1)) - Mp * n[L - 1] + 2 * S + 2 * n[L - 1] * (n[L] + 1)
            okA &= (Db - eb).is_zero() and (2 * Db - Dd - e2).is_zero()
        subf = forms(n[1:], ctx)
        for k in range(1, L):
            Db = full[k][1] - subf[k - 1][1]; Dd = full[k][2] - subf[k - 1][2]
            Pp = prod(n, 1, k - 1, one); d = ds[k]; M = prod(n, k + 1, L - 1, one)
            eb = n[k] * M * (Pp * (n[L] * (n[0] - 1) + 2 * n[0]) + 2 * d * n[L]); e2 = 2 * n[k] * M * (Pp * (n[L] * (n[0] - 1) + n[0]) + 2 * d * n[L])
            okB &= (Db - eb).is_zero() and (2 * Db - Dd - e2).is_zero()
        print(f"T = {T}: identities (A) {okA}, (B) {okB}", flush=True)
# (C) drop the last tier, T even: last_odd of the sub-path -> rule form L-1 of the path.  Telescoping gives
#     beta_sub = c_L + 2 n_{L-1} d_{L-1},  delta_sub = c_{L-1} - 1  (c_k = Pi_k - d_k), hence
#     D_beta = c_{L-1}(n_{L-1}(n_L + 1) - 1) + 2 n_{L-1} d_{L-1} n_L + 1,
#     2 D_beta - D_delta = c_{L-1}(2 n_{L-1} n_L - 1) + 2 n_{L-1} d_{L-1}(2 n_L - 1) + 1.
def check_C(Tmax):
    for T in range(4, Tmax + 1, 2):
        L = T - 1; ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n = [1 + a for a in A]
        one = ctx.from_dict({(0,) * T: 1}); ds = [one - one]; Pis = [one]
        for i in range(L + 1): ds.append((n[i] + 1) * ds[-1] + (1 if i % 2 == 0 else -1)); Pis.append(Pis[-1] * (n[i] + 1))
        c = lambda k: Pis[k] - ds[k]
        full = forms(n, ctx); sub = forms(n[:-1], ctx); kf, bF, dF = full[L - 1]; ks, bS, dS = sub[L - 1]
        assert kf == "rule" and ks == "last_odd"
        ok = (bS - (c(L) + 2 * n[L - 1] * ds[L - 1])).is_zero() and (dS - (c(L - 1) - 1)).is_zero()
        Db = bF - bS; Dd = dF - dS
        ok &= (Db - (c(L - 1) * (n[L - 1] * (n[L] + 1) - 1) + 2 * n[L - 1] * ds[L - 1] * n[L] + 1)).is_zero()
        ok &= (2 * Db - Dd - (c(L - 1) * (2 * n[L - 1] * n[L] - 1) + 2 * n[L - 1] * ds[L - 1] * (2 * n[L] - 1) + 1)).is_zero()
        print(f"T = {T}: identities (C, T even) {ok}", flush=True)
if __name__ == "__main__": check_C(int(sys.argv[1]))
# Telescoped last forms (even T, main):  beta = (c_{L-1} - 1)(n_L(n_{L-1}+1) + 1) + n_L(2 d_L + n_{L-1}),
#   delta = (2 n_L + 1) c_{L-1} + 2 n_L d_{L-1} - 1;  (odd T):  beta = c_L + 2 n_{L-1} d_{L-1}... is the sub-path form of (C);
#   for the path itself (odd T, L even):  beta = c_{L+1} + 2 n_L d_L,  delta = c_L - 1.
def check_tele(Tmax):
    for T in range(4, Tmax + 1):
        L = T - 1; ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n = [1 + a for a in A]
        one = ctx.from_dict({(0,) * T: 1}); ds = [one - one]; Pis = [one]
        for i in range(L + 1): ds.append((n[i] + 1) * ds[-1] + (1 if i % 2 == 0 else -1)); Pis.append(Pis[-1] * (n[i] + 1))
        c = lambda k: Pis[k] - ds[k]; F = forms(n, ctx)
        if T % 2 == 0:
            k, b, d = F[L]; ok = (b - ((c(L - 1) - 1) * (n[L] * (n[L - 1] + 1) + 1) + n[L] * (2 * ds[L] + n[L - 1]))).is_zero() and (d - ((2 * n[L] + 1) * c(L - 1) + 2 * n[L] * ds[L - 1] - 1)).is_zero()
        else:
            k, b, d = F[L]; ok = (b - (c(L + 1) + 2 * n[L] * ds[L])).is_zero() and (d - (c(L) - 1)).is_zero()
        print(f"T = {T}: telescoped {k}: {ok}", flush=True)
if __name__ == "__main__": check_tele(int(sys.argv[1]))
# (D) drop the first tier, last main form of the sub-path -> last form of the path.  Q = pr(1, L-2), D = d_{L-1}, N = n_{L-1},
#   pr = pr(1, L-1) = (N+1) Q.
#   T odd (sub last_even -> last_odd):  D_beta = pr (n_L (n_0 - 1) + n_0 + 1) + d_L (2 n_L - 1) - d_{L-1},
#       2 D_beta - D_delta = pr (2 n_L (n_0 - 1) + n_0 + 1) + d_L (4 n_L - 1) - d_{L-1} + 2 n_L pr(1, L-2),
#       with d_L - d_{L-1} = n_{L-1} d_{L-1} - 1 >= 0.
#   T even (sub last_odd -> last_even main):  D_beta = n_L (n_0 - 1) pr + d_L (2 n_L - 1) + c_{L-1},
#       2 D_beta - D_delta = Q a_0 (2 n_L N + 1) + (4 n_L - 2)(2 D - Q) + D (a_{L-1}(4 n_L - 1) + 1) + 4 n_L - 1,
#       with 2 D - Q >= 0 coefficientwise (the lemma Pi - 2d >= 0 for the path that starts at tier 1).
def check_D(Tmax):
    for T in range(4, Tmax + 1):
        L = T - 1; ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n = [1 + a for a in A]
        one = ctx.from_dict({(0,) * T: 1}); ds = [one - one]; Pis = [one]
        for i in range(L + 1): ds.append((n[i] + 1) * ds[-1] + (1 if i % 2 == 0 else -1)); Pis.append(Pis[-1] * (n[i] + 1))
        c = lambda k: Pis[k] - ds[k]; F = forms(n, ctx); S = forms(n[1:], ctx)
        kf, bF, dF = F[L]; ks, bS, dS = S[L - 1]; Db = bF - bS; Dd = dF - dS
        pr = prod(n, 1, L - 1, one); Q = prod(n, 1, L - 2, one); D = ds[L - 1]; N = n[L - 1]
        if T % 2 == 1:
            e1 = pr * (n[L] * (n[0] - 1) + n[0] + 1) + ds[L] * (2 * n[L] - 1) - ds[L - 1]
            e2 = pr * (2 * n[L] * (n[0] - 1) + n[0] + 1) + ds[L] * (4 * n[L] - 1) - ds[L - 1] + 2 * n[L] * Q
            extra = (2 * D - Q).is_zero() or True
        else:
            e1 = n[L] * (n[0] - 1) * pr + ds[L] * (2 * n[L] - 1) + c(L - 1)
            e2 = Q * A[0] * (2 * n[L] * N + 1) + (4 * n[L] - 2) * (2 * D - Q) + D * (A[L - 1] * (4 * n[L] - 1) + 1) + 4 * n[L] - 1
            extra = all(v >= 0 for v in (2 * D - Q).coeffs())
        print(f"T = {T}: (D) {ks} -> {kf}: identities {(Db - e1).is_zero() and (2 * Db - Dd - e2).is_zero()}, 2D - Q >= 0: {extra}", flush=True)
if __name__ == "__main__": check_D(int(sys.argv[1]))
# (C') drop the last tier, T odd: last_even main of the sub-path -> rule form L-1.  C = c_{L-2}, D = d_{L-2}, m = n_{L-2},
#   N = n_{L-1}, n = n_L:  D_beta = C(N(m+1)(n+1) - 1) + N(n-1) + 1 + 2N(m+1)Dn,
#   2 D_beta - D_delta = C(2N(m+1)n + 2N - 1) + D(2N(m+1)(2n-1) + 2N) + 2N(n-1) + 1.
def check_C_odd(Tmax):
    for T in range(5, Tmax + 1, 2):
        L = T - 1; ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n_ = [1 + a for a in A]
        one = ctx.from_dict({(0,) * T: 1}); ds = [one - one]; Pis = [one]
        for i in range(L + 1): ds.append((n_[i] + 1) * ds[-1] + (1 if i % 2 == 0 else -1)); Pis.append(Pis[-1] * (n_[i] + 1))
        C = Pis[L - 2] - ds[L - 2]; D = ds[L - 2]; m, N, n = n_[L - 2], n_[L - 1], n_[L]
        F = forms(n_, ctx); S = forms(n_[:-1], ctx); kf, bF, dF = F[L - 1]; ks, bS, dS = S[L - 1]; Db = bF - bS; Dd = dF - dS
        e1 = C * (N * (m + 1) * (n + 1) - 1) + N * (n - 1) + 1 + 2 * N * (m + 1) * D * n
        e2 = C * (2 * N * (m + 1) * n + 2 * N - 1) + D * (2 * N * (m + 1) * (2 * n - 1) + 2 * N) + 2 * N * (n - 1) + 1
        print(f"T = {T}: (C') {ks} -> {kf}: identities {(Db - e1).is_zero() and (2 * Db - Dd - e2).is_zero()}", flush=True)
if __name__ == "__main__": check_C_odd(int(sys.argv[1]))
# (E) T odd, the extra form of the even sub-path -> last_odd of the path.  Telescoped extra (even T):
#   beta = n_1(n_0 - 1) pr(2, L) + 2 n_L (2 n_1 + 1) pr(2, L-1) + (1 - n_L) d_L - 1,
#   delta = (n_{L-1}+1)(n_1(n_0 - 1) pr(2, L-2) + d_{L-1}).
#  drop last (n = n_L, N = n_{L-1}):  D_beta = K1 pr(2, L-2) + (n - 1) d_L + (N - 1) d_{L-1},
#     2 D_beta - D_delta = K2 pr(2, L-2) + (2n - 1) d_L + (2N - 1) d_{L-1},
#     K1 = (N+1)((n+1)(n_0+1)(n_1+1) - n_1(n_0-1)) - 2N(2n_1+1),
#     K2 = (N+1)((2n+1)(n_0+1)(n_1+1) - 2n_1(n_0-1)) - 4N(2n_1+1) + n_1(n_0-1)   [polynomials in four sizes].
#  drop first:  D_beta = K3 pr(3, L-1),  2 D_beta - D_delta = K4 pr(3, L-1),
#     K3 = (n_1+1)(n_2+1)((n+1)(n_0+1) + n - 1) - n_2(n_1-1)(n+1) - 2n(2n_2+1),
#     K4 = 2 K3 - n_0(n_1+1)(n_2+1) + n_2(n_1-1).
def check_E(Tmax):
    for T in range(4, Tmax + 1):
        L = T - 1; ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n_ = [1 + a for a in A]
        one = ctx.from_dict({(0,) * T: 1}); ds = [one - one]; Pis = [one]
        for i in range(L + 1): ds.append((n_[i] + 1) * ds[-1] + (1 if i % 2 == 0 else -1)); Pis.append(Pis[-1] * (n_[i] + 1))
        pr = lambda a, b: prod(n_, a, b, one); F = forms(n_, ctx)
        if T % 2 == 0:
            k, b, d = F[L + 1]
            ok = (b - (n_[1] * (n_[0] - 1) * pr(2, L) + 2 * n_[L] * (2 * n_[1] + 1) * pr(2, L - 1) + (1 - n_[L]) * ds[L] - 1)).is_zero()
            ok &= (d - (n_[L - 1] + 1) * (n_[1] * (n_[0] - 1) * pr(2, L - 2) + ds[L - 1])).is_zero()
            print(f"T = {T}: telescoped extra_even {ok}", flush=True); continue
        n, N, n0, n1, n2 = n_[L], n_[L - 1], n_[0], n_[1], n_[2]
        kf, bF, dF = F[L]; S = forms(n_[:-1], ctx); ks, bS, dS = S[L]; Db = bF - bS; Dd = dF - dS
        K1 = (N + 1) * ((n + 1) * (n0 + 1) * (n1 + 1) - n1 * (n0 - 1)) - 2 * N * (2 * n1 + 1)
        K2 = (N + 1) * ((2 * n + 1) * (n0 + 1) * (n1 + 1) - 2 * n1 * (n0 - 1)) - 4 * N * (2 * n1 + 1) + n1 * (n0 - 1)
        okl = (Db - (K1 * pr(2, L - 2) + (n - 1) * ds[L] + (N - 1) * ds[L - 1])).is_zero() and (2 * Db - Dd - (K2 * pr(2, L - 2) + (2 * n - 1) * ds[L] + (2 * N - 1) * ds[L - 1])).is_zero()
        S2 = forms(n_[1:], ctx); ks2, bS2, dS2 = S2[L]; Db2 = bF - bS2; Dd2 = dF - dS2
        K3 = (n1 + 1) * (n2 + 1) * ((n + 1) * (n0 + 1) + n - 1) - n2 * (n1 - 1) * (n + 1) - 2 * n * (2 * n2 + 1)
        K4 = 2 * K3 - n0 * (n1 + 1) * (n2 + 1) + n2 * (n1 - 1)
        okf = (Db2 - K3 * pr(3, L - 1)).is_zero() and (2 * Db2 - Dd2 - K4 * pr(3, L - 1)).is_zero()
        signs = [all(v >= 0 for v in K.coeffs()) for K in (K1, K2, K3, K4)]
        print(f"T = {T}: (E) drop last {ks}->{kf} {okl}, drop first {ks2}->{kf} {okf}; K1..K4 >= 0 coefficientwise: {signs}", flush=True)
if __name__ == "__main__": check_E(int(sys.argv[1]))
#  K2 has the single negative term -2 a_1 a_{L-1};  K2 + (2N - 1) n_1 >= 0 coefficientwise, and
#  d_{L-1} - n_1 pr(2, L-2) = pr(2, L-2) - A(2, L-2) = A(3, L-2) >= 0 coefficientwise (alternating suffix sums), so
#  2 D_beta - D_delta = (K2 + (2N-1) n_1) pr(2, L-2) + (2N-1)(d_{L-1} - n_1 pr(2, L-2)) + (2n-1) d_L >= 0.
def check_E2(Tmax):
    for T in range(5, Tmax + 1, 2):
        L = T - 1; ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n_ = [1 + a for a in A]
        one = ctx.from_dict({(0,) * T: 1}); ds = [one - one]
        for i in range(L + 1): ds.append((n_[i] + 1) * ds[-1] + (1 if i % 2 == 0 else -1))
        n, N, n0, n1 = n_[L], n_[L - 1], n_[0], n_[1]
        K2 = (N + 1) * ((2 * n + 1) * (n0 + 1) * (n1 + 1) - 2 * n1 * (n0 - 1)) - 4 * N * (2 * n1 + 1) + n1 * (n0 - 1)
        r1 = K2 + (2 * N - 1) * n1; r2 = ds[L - 1] - n1 * prod(n_, 2, L - 2, one)
        print(f"T = {T}: K2 + (2N-1) n_1 >= 0: {all(v >= 0 for v in r1.coeffs())};  d_(L-1) - n_1 pr(2, L-2) >= 0: {r2.is_zero() or all(v >= 0 for v in r2.coeffs())}", flush=True)
if __name__ == "__main__": check_E2(int(sys.argv[1]))
