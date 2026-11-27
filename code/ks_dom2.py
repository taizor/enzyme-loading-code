"""Dominant tier t0: O does a P1 keep at t0 (from - in Y).  Comparator B = K_{t0} (main flips + full killer at t0).
Classify by the full target side at t0 and B's side before t0; report invariant failures by (t - t0, state)."""
import random, sys, itertools, collections
from ks_rule import forms
from ks_phase2 import traj_O, traj_B
random.seed(int(sys.argv[1])); T = int(sys.argv[2]); L = T - 1
fail = collections.Counter(); tot = collections.Counter(); finals_bad = collections.Counter(); found = 0
for _ in range(int(sys.argv[3])):
    t0 = random.randint(1, L - 1)
    ns = [random.randint(1, 3) for _ in range(T)]; ns[t0] = random.randint(20, 200)
    Wv = max(forms(ns))
    if Wv >= ns[t0] * (ns[t0] + 1) - 1: continue
    found += 1
    B = traj_B(ns, Wv, 'Ki', t0); tgt = B[t0][1]; pre = B[t0 - 1][1]
    for st in ("h", "l"):
        for ch in itertools.product(("flip", "keep"), repeat=L - 1):
            ch = (None,) + ch
            if ch[t0] != "keep": continue
            for kt in range(t0 + 1, L):
                for k in ("K6", "K4", "K3", "P1"):
                    O = traj_O(ns, Wv, st, ch, kt, k)
                    if O is None or O[t0 - 1][1] != '-': continue
                    for t in range(t0, L):
                        (a, sa, _), (b, sb, _) = O[t], B[t]
                        need = 1 if (sb == '-' and sa == '+') else 0
                        key = (st, pre, tgt, t - t0, sb, sa); tot[key] += 1
                        if b - a < need - 1e-9: fail[key] += 1
                    (a, sa, _), (b, sb, _) = O[-1], B[-1]; p = ns[L]
                    FO = (p + 1) * a - 1 if sa == '-' else p * a + p - 1
                    FB = (p + 1) * b - 1 if sb == '-' else p * b + p - 1
                    if FO > FB + 1e-9: finals_bad[(st, pre, tgt)] += 1
print("T", T, "dominant sizes", found, "finals bad", dict(finals_bad))
for k in sorted(tot): print("  (start, B side before t0, full target, t-t0, B, O)", k, "fail", fail[k], "/", tot[k])
