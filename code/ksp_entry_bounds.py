"""Numeric check of the bounds used in Lemma 84 (entering letters after alternating carriers, W >= W_t):
 (i)   sup-norm of H_t <= 2 Pi_{t+1} - 2;
 (ii)  |s_c^(t)| <= Lambda_t K1,  |s_p^(t)| <= Lambda_t (W+1),  Lambda_t = prod_{j=t+1}^{L-1} (W + n_j + 1), K1 = W(W+1) + A_L;
 (iii) W_t >= n_t M_t (n_L+1) Pi_t - 2  and  W_t >= 6 n_t Pi_t  and  2 n_L + 2 <= W_t;
 (iv)  the two final inequalities  (W-1) K1 Lam >= 2 n Pi [Lam (K1+1) + M (x+z)]   and
       (W^2 - 1) Lam >= 2 n Pi [Lam (W + 2c + 2) + M (x + z)]   at W = W_t (and above).
Usage: ksp_entry_bounds.py ntests"""
import sys, random, numpy as np
sys.argv_keep = sys.argv[:]; NT = int(sys.argv[1]); sys.argv = ["x", "5", "0"]
import ksp_p1 as P
A = P.A; random.seed(7); bad = [0] * 6; tot = 0
for _ in range(NT):
    T = random.randint(4, 10); L = T - 1; ns = [random.choice([1, 1, 2, 3, 6, 20]) for _ in range(T)]; rts = P.roots(ns)
    for t in range(1, L - 1):
        tot += 1; n = ns[t]; Pi = np.prod([v + 1.0 for v in ns[:t]]); M = np.prod([v + 1.0 for v in ns[t + 1:L]]); c = ns[L]; b = ns[L - 1]
        U = np.array([[1.0, 0], [0, 1.0]]); hp, hm = A.h_pair(t - 1, ns, U)
        if max(hp.max(), hm.max()) > 2 * Pi - 2 + 1e-9: bad[0] += 1
        Wt = rts[t]
        if Wt < n * M * (c + 1) * Pi - 2 - 1e-9 or Wt < 6 * n * Pi - 1e-9 or 2 * c + 2 > Wt + 1e-9: bad[2] += 1
        for f in (1.0, 1.7, 30.0):
            W = f * Wt; r = np.array([[g(b, c, W) for g in P.RT]])
            for s in range(L - 2, t, -1): r = (A.mat(P.carriers("alt", s)[0], ns[s], W) @ r.T).T
            Lam = np.prod([W + v + 1.0 for v in ns[t + 1:L]]); x = (c + 1) * (W + 2) - 1; z = W + 1; K1 = W * (W + 1) + x
            if abs(r[0, 3]) > Lam * K1 * (1 + 1e-12) or abs(r[0, 6]) > Lam * (W + 1) * (1 + 1e-12): bad[1] += 1
            if abs(r[0, 4] - Lam * K1) > 1e-9 * Lam * K1 or abs(r[0, 8] - Lam * (W + 1)) > 1e-9 * Lam * (W + 1): bad[3] += 1
            if (W - 1) * K1 * Lam < 2 * n * Pi * (Lam * (K1 + 1) + M * (x + z)): bad[4] += 1
            if (W * W - 1) * Lam < 2 * n * Pi * (Lam * (W + 2 * c + 2) + M * (x + z)): bad[5] += 1
print(f"{tot} (size, t) pairs; violations: (i) {bad[0]}, (ii) {bad[1]}, (iii) {bad[2]}, carried s_K1 / s_P2 formulas {bad[3]}, (iv) {bad[4]}, {bad[5]}")
