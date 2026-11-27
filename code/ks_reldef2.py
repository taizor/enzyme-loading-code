"""Per-state minima of b - a (minus 1 in (B-,O+)) for start-l/dl chains vs K_0 at odd T, non-dominant sizes;
also the final check F_O <= F_B = K_0."""
import random, sys, itertools, collections
from ks_rule import forms
import ks_phase2 as P
random.seed(int(sys.argv[1])); T = int(sys.argv[2]); L = T - 1
st_min = collections.defaultdict(lambda: 9e9); fin = 9e9; fin_rel = 9e9; used = 0
for _ in range(int(sys.argv[3])):
    ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 40) for _ in range(T)]
    Wv = max(forms(ns))
    if any(Wv < n * (n + 1) - 1 for n in ns): continue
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
                        key = (t == 0, t == L - 1, sb, sa)
                        st_min[key] = min(st_min[key], b - a - (1 if (sb, sa) == ('-', '+') else 0))
                    a, sa, _ = O[-1]; FO = (p + 1) * a - 1 if sa == '-' else p * a + p - 1
                    fin = min(fin, FB - FO); fin_rel = min(fin_rel, (FB - FO) / FB)
print(f"T = {T}, sizes {used}: min F_B - F_O = {fin:.4g} (rel {fin_rel:.3g})")
for k in sorted(st_min): print("  (start, last, B, O) =", k, f"{st_min[k]:.4g}")
