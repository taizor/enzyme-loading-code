"""Scaled invariant and finals for start-l/dl vs K_0 at sizes where C1 fails (near the dominance threshold), odd T."""
import random, sys, itertools
from fractions import Fraction as F
from ks_rule import forms
import ks_phase2 as P
random.seed(int(sys.argv[1])); T = int(sys.argv[2]); L = T - 1
used = viol = 0; fin = 9e9; mins = 9e9
while used < int(sys.argv[3]):
    ns = [random.randint(1, 4) for _ in range(T)]
    t0 = random.randint(1, T - 2); Pr = 1
    for u in range(T):
        if u != t0: Pr *= ns[u] + 1
    ns[t0] = max(1, Pr - 1 + random.randint(-3, 40))
    Wv = max(forms(ns)); X = Wv + 1
    if any(Wv < n * (n + 1) - 1 for n in ns): continue
    n = ns[t0]; c = 1 - ns[0] / X
    if (n + 1) * c >= n * X / (X - n): continue           # want C1 to fail
    B = P.traj_B(ns, Wv, 'K0')
    if B[0][1] != '+': continue
    used += 1; p = ns[L]; FB = (p + 1) * B[-1][0] - 1
    for st in ("l", "dl"):
        for ch in itertools.product(("flip", "keep"), repeat=L - 1):
            ch = (None,) + ch
            for kt in (range(1, L) if st == "l" else [-1]):
                for k in ("K6", "K4", "K3", "P1"):
                    if st == "dl" and k != "K6": continue
                    O = P.traj_O(ns, Wv, st, ch, kt, k)
                    if O is None: continue
                    for t in range(L):
                        (a, sa, _), (b, sb, _) = O[t], B[t]
                        need = (c * a + (1 if (sb, sa) == ('-', '+') else 0)) if sa != sb else a
                        if b < need - 1e-9 * a: viol += 1
                        mins = min(mins, (b - need) / a)
                    a, sa, _ = O[-1]; FO = (p + 1) * a - 1 if sa == '-' else p * a + p - 1
                    fin = min(fin, (FB - FO) / FB)
print(f"T = {T}: C1-failing sizes {used}, violations of (scaled out of phase, b >= a in phase) {viol}, min slack/a {mins:.3g}, min (F_B-F_O)/F_B {fin:.3g}")
