"""The X part of Proposition 81 for the alternating carrier word, as a ONE-DIMENSIONAL system (exact derivation in NOTES):
 u0 = (A_L, -(W+1)), A_L = (n_L+1)(W+2) - 1;  p_t = h_t(u0), q_t = h_t(-u0):
   p_0 = (n_0+1) A_L + n_0 (W+1),  q_0 = n_0 A_L + (n_0+1)(W+1),
   p_t = max(n p + (n+1) A_L, (n+1) q + n (W+1)),  q_t = max(n q + (n+1)(W+1), (n+1) p + n A_L)      (n = n_t)
 (X_t)  n_t M_t max(p_{t-1} + A_L, q_{t-1} + W + 1) <= R_t,   1 <= t <= L-2,
   R_t = (W+1)^2 - (W+2) sum_{t<j<=L-1} n_j (P_{j+1} if j = L-1 mod 2 else M_j) + M_t - 1.
Prints, for each t, the threshold of (X_t) and compares with W_t and max_{j<=t} W_j, max_j W_j.  Usage: ksp_xpart.py T nsizes [nmax] [seed]"""
import sys, random, sympy as sp
from ksp_rule import all_forms
T = int(sys.argv[1]); NSZ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 4; SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
L = T - 1
def pr(ns, a, b):
    x = 1
    for u in range(a, b + 1): x *= ns[u] + 1
    return x
def slack(ns, W, t):
    AL = (ns[L] + 1) * (W + 2) - 1; n0 = ns[0]; p = (n0 + 1) * AL + n0 * (W + 1); q = n0 * AL + (n0 + 1) * (W + 1)
    for s in range(1, t):
        m = ns[s]; p, q = max(m * p + (m + 1) * AL, (m + 1) * q + m * (W + 1)), max(m * q + (m + 1) * (W + 1), (m + 1) * p + m * AL)
    M = lambda i: pr(ns, i + 1, L - 1); P = lambda k: pr(ns, k, L)
    R = (W + 1) ** 2 - (W + 2) * sum(ns[j] * (P(j + 1) if (j - (L - 1)) % 2 == 0 else M(j)) for j in range(t + 1, L)) + M(t) - 1
    return R - ns[t] * M(t) * max(p + AL, q + W + 1)
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(x) for x in ns]):
        bb, d = float(bb), float(d); pp, qq = 2 - bb, 1 - 2 * bb + d; out.append((-pp + (pp * pp - 4 * qq) ** 0.5) / 2)
    return out
random.seed(SEED); stat = {"= W_t": 0, "= max_{j<=t} W_j": 0, "other": 0}; viol = 0; tot = 0
for _ in range(NSZ):
    ns = [random.randint(1, NMAX) for _ in range(T)]; r = roots(ns); line = []
    for t in range(1, L - 1):
        lo, hi = 0.0, 4 * max(r)
        for _ in range(80):
            m = (lo + hi) / 2
            if slack(ns, m, t) >= 0: hi = m
            else: lo = m
        tot += 1; viol += hi > max(r[:L - 1]) * (1 + 1e-9)
        k = "= W_t" if abs(hi - r[t]) < 1e-7 * hi else ("= max_{j<=t} W_j" if abs(hi - max(r[:t + 1])) < 1e-7 * hi else "other")
        stat[k] += 1; line.append(f"{hi:.3f}({k})")
    if NSZ <= 6: print(ns, [round(x, 3) for x in r[:L - 1]], line)
print(f"T = {T}: {tot} (size, t) pairs; threshold of (X_t): {stat}; exceeding max_(i<=L-2) W_i: {viol}")
