"""Phase comparison for the dead chains (reduced grammar).  O: arbitrary chain (start, Y flips/keeps, one killer, D flips).
B: its dominator from the assignment (s = 0 start -> the full D-start chain K_0; full killer at i -> main-end flips + full
killer at i (K_i); otherwise -> main-end flips, no killer (K_L)).  Record b - a and b/a per tier by phase state."""
import random, sys, collections, itertools
from ks_rule import forms
def flip(n, side, x): return ((n + 1) * x, '+') if side == '-' else (n + (n + 1) * x, '-')
def run(ns, Wv, ostart, ochoices, okill_t, okill):
    T = len(ns); L = T - 1; rho = lambda t: (Wv + 1) / (Wv - ns[t] + 1)
    # O
    a, sa, dom_a = {"h": (ns[0] + 1, '+', 'Y'), "l": (ns[0] * rho(0), '-', 'Y'), "dh": (ns[0], '+', 'D'), "dl": (ns[0] * rho(0), '-', 'D')}[ostart]
    traj = [(0, a, sa, dom_a)]
    for t in range(1, L):
        n = ns[t]; r = rho(t)
        if dom_a == 'Y' and t == okill_t:
            if okill == 'K6' and sa == '+': a, sa = n + n * a, '+'
            elif okill == 'K4' and sa == '+': a, sa = n + n * a, '-'
            elif okill == 'K3' and sa == '-': a, sa = n * a, '+'
            elif okill == 'P1' and sa == '-': a, sa = n * r * a, '-'
            else: return None
            dom_a = 'D'
        elif dom_a == 'Y' and ochoices[t] == 'keep':
            a = n + 1 + n * a if sa == '+' else n * r * a
        else: a, sa = flip(n, sa, a)
        traj.append((t, a, sa, dom_a))
    if dom_a == 'Y': return None                       # dead chains only
    p = ns[L]; FO = (p + 1) * a - 1 if sa == '-' else p * a + p - 1
    return FO, traj
if __name__ == "__main__":
    random.seed(int(sys.argv[1])); T = int(sys.argv[2]); worst = 0; cnt = 0
    for _ in range(int(sys.argv[3])):
        ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 40) for _ in range(T)]
        F = forms(ns); Wv = max(F); L = T - 1
        for st in ("h", "l", "dh", "dl"):
            for ch in itertools.product(("flip", "keep"), repeat=L - 1):
                ch = (None,) + ch
                for kt in range(1, L):
                    for k in ("K6", "K4", "K3", "P1"):
                        if st in ("dh", "dl") and kt != 1: continue
                        r = run(ns, Wv, st, ch, kt if st in ("h", "l") else -1, k)
                        if r is None: continue
                        FO, traj = r; cnt += 1
                        worst = max(worst, FO - Wv)
    print(f"T = {T}: {cnt} dead chains, max (F_O - W) at W = max K: {worst:.6g}  (<= 0 means every chain is safe)")
