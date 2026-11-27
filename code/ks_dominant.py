"""Residual (i) of Lemma 58: a P1 keep of O at a tier t with W < n_t(n_t+1) - 1 ('dominant' tier: n_t + 1 >
prod_{u != t}(n_u+1) is then necessary).  Test the comparator B = K_t (main end, full killer at t): invariants after t
(in phase b >= a; B-,O+: b >= a+1; B+,O-: b >= a) and the final comparison.  Sizes: one large n_t."""
import random, sys, itertools, collections
from ks_rule import forms
from ks_phase2 import traj_O, traj_B
random.seed(int(sys.argv[1])); T = int(sys.argv[2]); L = T - 1
st = collections.Counter(); finals_bad = 0; found = 0
for _ in range(int(sys.argv[3])):
    t0 = random.randint(1, L - 1)
    ns = [random.randint(1, 3) for _ in range(T)]; ns[t0] = random.randint(20, 200)
    F = forms(ns); Wv = max(F)
    if Wv >= ns[t0] * (ns[t0] + 1) - 1: continue
    found += 1
    for start in ("h",):
        for ch in itertools.product(("flip", "keep"), repeat=L - 1):
            ch = (None,) + ch
            if ch[t0] != "keep": continue
            for kt in range(1, L):
                for k in ("K6", "K4", "K3", "P1"):
                    O = traj_O(ns, Wv, start, ch, kt, k)
                    if O is None: continue
                    # P1 keep at t0 requires O on - side in Y at t0-1 and kt > t0
                    if not (O[t0 - 1][1] == '-' and O[t0 - 1][2] == 'Y' and kt > t0): continue
                    B = traj_B(ns, Wv, 'Ki', t0)
                    for t in range(t0, L):
                        (a, sa, da), (b, sb, db) = O[t], B[t]
                        need = 1 if (sb == '-' and sa == '+') else 0
                        st[(sa == sb, sa, sb, b - a >= need - 1e-9)] += 1
                    (a, sa, _), (b, sb, _) = O[-1], B[-1]; p = ns[L]
                    FO = (p + 1) * a - 1 if sa == '-' else p * a + p - 1
                    FB = (p + 1) * b - 1 if sb == '-' else p * b + p - 1
                    if FO > FB + 1e-9: finals_bad += 1
print("dominant-tier sizes:", found, " invariant states:", dict(st), " finals O > B:", finals_bad)
