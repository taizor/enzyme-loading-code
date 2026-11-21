"""Dominant tier t0 in 1..L-1 (W < n(n+1)-1).  Full scheme:
  O with a P1 move (keep or kill) at t0  -> B = K_{t0};  scaled invariant with c = 1/rho_{t0} after t0 (c = 1 before).
  O from l/dl (s = 0) otherwise          -> B = K_0 (odd T; for even T K_0 starts at dl0, c = 1); c = 1/rho_0.
  O from h otherwise                      -> Lemma 58 assignment (K_i full killer at i, else K_L), c = 1.
Invariants: in phase b >= a; (B+,O-): b >= c a; (B-,O+): b >= c a + 1.  Plus finals F_O <= F_B."""
import random, sys, itertools, collections
from ks_rule import forms
from ks_phase2 import traj_O, traj_B
random.seed(int(sys.argv[1])); MODE = sys.argv[4] if len(sys.argv) > 4 else 'dom'; T = int(sys.argv[2]); L = T - 1
viol = collections.Counter(); tot = collections.Counter(); fb = collections.Counter(); found = 0
def full_end(side, t0): return (side if (L - 1 - t0) % 2 == 0 else ('-' if side == '+' else '+')) == '-'
for _ in range(int(sys.argv[3])):
    t0 = random.randint(1, L - 1)
    ns = [random.randint(1, 3) for _ in range(T)]
    if MODE == 'dom': ns[t0] = random.randint(10, 300)
    elif MODE == 'band':
        Pr = 1
        for u in range(T):
            if u != t0: Pr *= ns[u] + 1
        ns[t0] = max(1, Pr - 1 + random.randint(-3, 40))
    else: ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 30) for _ in range(T)]
    Wv = max(forms(ns)); X = Wv + 1
    if MODE == 'dom':
        if Wv >= ns[t0] * (ns[t0] + 1) - 1: continue
        if any(Wv < ns[u] * (ns[u] + 1) - 1 for u in range(T) if u != t0): continue
    else:
        if any(Wv < ns[u] * (ns[u] + 1) - 1 for u in range(T)): continue
        t0 = L + 5
    found += 1
    for st in ("h", "l", "dl"):
        for ch in itertools.product(("flip", "keep"), repeat=L - 1):
            ch = (None,) + ch
            for kt in (range(1, L) if st != "dl" else [-1]):
                for k in ("K6", "K4", "K3", "P1"):
                    if st == "dl" and k != "K6": continue
                    O = traj_O(ns, Wv, st, ch, kt, k)
                    if O is None: continue
                    p1 = t0 < L and st != "dl" and O[t0 - 1][2] == 'Y' and O[t0 - 1][1] == '-' and (kt == t0 and k == "P1" or kt > t0 and ch[t0] == "keep")
                    if p1: B = traj_B(ns, Wv, 'Ki', t0); kind = "Kt0"; cs = lambda t: 1 if t < t0 else (X - ns[t0]) / X
                    elif st in ("l", "dl"): B = traj_B(ns, Wv, 'K0'); kind = "K0"; cs = lambda t: (X - ns[0]) / X
                    else:
                        i = kt; side_after = O[kt][1]
                        full = full_end(side_after, kt)
                        B = traj_B(ns, Wv, 'Ki', i) if full else traj_B(ns, Wv, 'KL'); kind = "Ki" if full else "KL"; cs = lambda t: 1
                    for t in range(L):
                        (a, sa, _), (b, sb, _) = O[t], B[t]; c = cs(t)
                        need = a if sa == sb else (c * a + (1 if sb == '-' else 0))
                        tot[kind] += 1
                        if b < need - 1e-9 * max(1, a): viol[(kind, st, t - t0, sb, sa)] += 1
                    (a, sa, _), (b, sb, _) = O[-1], B[-1]; p = ns[L]
                    FO = (p + 1) * a - 1 if sa == '-' else p * a + p - 1
                    FB = ((p * b - 1) if kind == 'KL' else (p + 1) * b - 1) if sb == '-' else p * b + p - 1
                    if FO > FB + 1e-9 or FB > Wv + 1e-6:
                        fb[kind] += 1
                        if fb[kind] == 1: print("  ex", kind, ns, t0, st, kt, k, "O end", O[-1][1], "B end", B[-1][1], FO, FB, Wv)
print(f"T {T}: dominant sizes {found}; checks {dict(tot)}; violations {sum(viol.values())} {dict(list(viol.items())[:6])}; finals bad {dict(fb)}")
