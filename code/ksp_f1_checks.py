"""Checks for Theorem 86 (family F1, canonical tail, all single-variable prefixes):
 (A) symbolic: Q_0 == R_0 - n_0 M_0 (x + z)  (alternating carriers, X on tier 0), T = 4..Tmax;
 (B) numeric, random carrier words (all seven carriers per tier) at W = f max_{i<=L-2} W_i, f >= 1:
     s_K = Lam' (K1, -1), s_P = Lam' (-(2c+1), z), Lam' = (W+b+1) prod (W - g_j);  |s_c| <= Lam' K1;  |s_p| <= Lam' z;
     |sigma| <= Lam' (b+1)/(W+b+1)  (s_U = -sigma u0);   s_f >= 0;
     and the value of every first letter against the carried tail is >= 0.
Usage: ksp_f1_checks.py Tmax ntests"""
import sys, random, pickle, numpy as np, sympy as sp
Tmax = int(sys.argv[1]); NT = int(sys.argv[2]); sys.argv = ["x", "5", "0"]
import ksp_p1 as P
from ksp_rule import all_forms
A = P.A; W = sp.Symbol("W")
for T in range(4, Tmax + 1):
    L = T - 1; ns = sp.symbols(f"n0:{T}"); x = (ns[L] + 1) * (W + 2) - 1; z = W + 1
    pr = lambda a, b: sp.prod([ns[u] + 1 for u in range(a, b + 1)]) if a <= b else sp.Integer(1)
    M = lambda i: pr(i + 1, L - 1); Pk = lambda k: pr(k, L)
    R0 = (W + 1) ** 2 - (W + 2) * sum(ns[j] * (Pk(j + 1) if (j - (L - 1)) % 2 == 0 else M(j)) for j in range(1, L)) + M(0) - 1
    bf, df = all_forms(list(ns))[0]
    print(f"(A) T = {T}: Q_0 == R_0 - n_0 M_0 (x+z): {sp.expand(R0 - ns[0] * M(0) * (x + z) - ((W + 1) ** 2 - bf * (W + 2) + df)) == 0}", flush=True)
random.seed(5); bad = [0] * 6; tot = 0
CAR = {}
for _ in range(NT):
    T = random.randint(4, 9); L = T - 1; ns = [random.choice([1, 1, 2, 3, 6, 15]) for _ in range(T)]; rts = P.roots(ns)
    Wv = random.choice([1.0, 1.0, 1.3, 5.0, 100.0]) * max(rts[:L - 1]); b, c = ns[L - 1], ns[L]
    r = np.array([f(b, c, Wv) for f in P.RT]); x = (c + 1) * (Wv + 2) - 1; z = Wv + 1; K1 = Wv * (Wv + 1) + x; Lam = Wv + b + 1
    for t in range(L - 2, 0, -1):
        e = random.choice(A.MID["C0"]); Mx = A.mat(e, ns[t], Wv); g = Mx[1, 1]; r = Mx @ r; Lam *= (Wv - g)
    tot += 1; tol = 1e-9
    if abs(r[4] - Lam * K1) > tol * Lam * K1 or abs(r[5] + Lam) > tol * Lam * K1 or abs(r[7] + Lam * (2 * c + 1)) > tol * Lam * z or abs(r[8] - Lam * z) > tol * Lam * z: bad[0] += 1
    if abs(r[3]) > Lam * K1 * (1 + tol): bad[1] += 1
    if abs(r[6]) > Lam * z * (1 + tol): bad[2] += 1
    sig = abs(r[1]) / x
    if sig > Lam * (b + 1) / (Wv + b + 1) * (1 + tol) or abs(abs(r[2]) - sig * z) > tol * sig * z: bad[3] += 1
    if r[0] < -tol * abs(Lam): bad[4] += 1
    for kind in A.FIRST:
        for e in A.FIRST[kind]:
            v = A.mat(e, ns[0], Wv, 1, 9)[0]
            if v @ r < -1e-9 * (np.abs(v) @ np.abs(r)): bad[5] += 1
print(f"(B) {tot} random carrier words: violations: s_K/s_P formulas {bad[0]}, |s_c| {bad[1]}, |s_p| {bad[2]}, sigma {bad[3]}, s_f >= 0 {bad[4]}, first letters {bad[5]}")
