"""Relative-defect invariant for the starts l0 = dl0 = n0 rho0 against B = K_0 with start dh0 = n0 (non-dominant sizes):
 eta = n0/(W+1);  (B+,O-) and in phase: b >= (1-eta) a;  (B-,O+): b >= (1-eta) a + 1.  Report violations."""
import random, sys, itertools
from ks_rule import forms
import ks_phase2 as P
random.seed(int(sys.argv[1])); T = int(sys.argv[2]); L = T - 1; viol = 0; checked = 0; used = 0; mins = 9e9
for _ in range(int(sys.argv[3])):
    ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 40) for _ in range(T)]
    Wv = max(forms(ns))
    if any(Wv < n * (n + 1) - 1 for n in ns): continue
    B = P.traj_B(ns, Wv, 'K0')
    if B[0][1] != '+': continue           # only the case with deficit (K_0 starts at dh0)
    used += 1; eta = ns[0] / (Wv + 1)
    for st in ("l", "dl"):
        for ch in itertools.product(("flip", "keep"), repeat=L - 1):
            ch = (None,) + ch
            for kt in (range(1, L) if st == "l" else [-1]):
                for k in ("K6", "K4", "K3", "P1"):
                    if st == "dl" and k != "K6": continue
                    O = P.traj_O(ns, Wv, st, ch, kt, k)
                    if O is None: continue
                    for t in range(L):
                        (a, sa, _), (b, sb, _) = O[t], B[t]; checked += 1
                        need = (1 - eta) * a + (1 if (sb == '-' and sa == '+') else 0)
                        if b < need - 1e-9: viol += 1
                        if a > 0: mins = min(mins, (b - need) / a)
print(f"T = {T}: sizes {used}, checks {checked}, violations {viol}, min (b-need)/a {mins:.4g}")
