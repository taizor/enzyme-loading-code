"""Unsafe side of Theorem 4 from the moment determinant (numerical check of the short proof).

Keep [E:S_0] = a, [S_n] = b, [F] = u finite, every other species eps, and [E] = W * (total kinase complexes), so that
the kinase loading is exactly 1/W.  As eps -> 0, -det of the moment matrix tends to u a (W a + (W + 1 + p_0 - s_n) b).
On forward rungs close to the irreversible limit, s_n - p_0 is close to n, so for W < n - 1 and b/a large this is
negative.  The script builds such states for n = 2..N with all one-way fluxes positive, and checks with the true
Jacobian (60 digits) that (-1)^r e_r(J) < 0, i.e. there is a positive real eigenvalue.
Usage: nsite_unsafe_moment.py N"""
import sys, numpy as np, mpmath as mp
from nsite_general_check import setup, er_sign, theta, moment_det

mp.mp.dps = 60
if __name__ == "__main__":
    for n in range(2, int(sys.argv[1]) + 1):
        conv, crn, sp = setup(n); N, R = crn.nu_p.shape; r = N - 3; ix = {s: i for i, s in enumerate(sp)}
        ok = tot = 0; worst = dev = 0.0
        for back in (0.05, 0.01, 0.002):                     # backward one-way fluxes, forward net flux 1 on every step
            f = np.full(R, 1.0 + back); b = np.full(R, back)
            Th, PS, PC, PCp = theta(n, sp, f, b)
            spread = PS[n] - PC[0]                               # s_n - p_0
            for W in (n - 1 - 0.5, n - 1 - 0.1):
                if W <= 0 or W + 1 - spread >= 0:
                    continue
                a, u, eps = 1.0, 1.0, 1e-7
                bb = 2 * W * a / (spread - W - 1)                # b/a twice the bound W/(s_n - p_0 - W - 1)
                x = np.full(N, eps); x[ix["E:S0"]] = a; x[ix[f"S{n}"]] = bb; x[ix["F"]] = u
                XE = sum(x[ix[s]] for s in sp if s.startswith("E:")); x[ix["E"]] = W * XE
                limit = u * a * (W * a + (W + 1 - spread) * bb)
                sg, _ = er_sign(crn, sp, f, b, x, r); md = -moment_det(n, sp, x, PS, PC, PCp)
                XF = sum(x[ix[s]] for s in sp if s.startswith("F:"))
                tot += 1; ok += (sg == -1 and md < 0)
                worst = max(worst, XF / x[ix["F"]]); dev = max(dev, abs(md - limit) / abs(limit))
        print(f"n={n}: wrong sign (positive real eigenvalue) at kinase loading 1/W, W < n - 1, in {ok}/{tot} states; "
              f"phosphatase loading at most {worst:.1e}; -det vs its eps -> 0 limit: relative gap {dev:.1e}", flush=True)
