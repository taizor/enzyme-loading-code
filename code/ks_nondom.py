"""Lemma 58 invariants on NON-dominant sizes (W >= n_t(n_t+1) - 1 at every tier), main start only, and separately the
s = 0 / D starts against K_0: minimum of b - a per state."""
import random, sys, itertools, collections
from ks_rule import forms
import ks_phase2 as P
random.seed(int(sys.argv[1])); T = int(sys.argv[2]); L = T - 1
stats = collections.defaultdict(lambda: float("inf")); used = 0
for _ in range(int(sys.argv[3])):
    ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 40) for _ in range(T)]
    Wv = max(forms(ns))
    if any(Wv < n * (n + 1) - 1 for n in ns): continue
    used += 1
    for st in ("h", "l", "dh", "dl"):
        for ch in itertools.product(("flip", "keep"), repeat=L - 1):
            ch = (None,) + ch
            for kt in (range(1, L) if st in ("h", "l") else [-1]):
                for k in ("K6", "K4", "K3", "P1"):
                    if st in ("dh", "dl") and k != "K6": continue
                    O = P.traj_O(ns, Wv, st, ch, kt, k)
                    if O is None: continue
                    if st == "h":
                        B = P.traj_B(ns, Wv, 'Ki', kt) if O[-1][1] == '-' else P.traj_B(ns, Wv, 'KL')
                    else: B = P.traj_B(ns, Wv, 'K0')
                    for t in range(L):
                        (a, sa, da), (b, sb, db) = O[t], B[t]
                        key = ("main" if st == "h" else "start-" + st, sa == sb, sa, sb)
                        stats[key] = min(stats[key], b - a)
print("non-dominant sizes used:", used)
for key in sorted(stats): print(key, round(stats[key], 4))
