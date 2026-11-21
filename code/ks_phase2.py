"""Trajectories of O (arbitrary reduced dead chain) and its assigned dominator B; per tier record b - a by state
(phase in/out, O side, B side, domains).  Goal: find invariants for a Lemma-42-type phase comparison."""
import random, sys, collections, itertools
from ks_rule import forms
from ks_phase import flip
def traj_O(ns, Wv, ostart, ch, kt, k):
    T = len(ns); L = T - 1; rho = lambda t: (Wv + 1) / (Wv - ns[t] + 1)
    a, s, d = {"h": (ns[0] + 1, '+', 'Y'), "l": (ns[0] * rho(0), '-', 'Y'), "dh": (ns[0], '+', 'D'), "dl": (ns[0] * rho(0), '-', 'D')}[ostart]
    out = [(a, s, d)]
    for t in range(1, L):
        n = ns[t]; r = rho(t)
        if d == 'Y' and t == kt:
            if k == 'K6' and s == '+': a, s = n + n * a, '+'
            elif k == 'K4' and s == '+': a, s = n + n * a, '-'
            elif k == 'K3' and s == '-': a, s = n * a, '+'
            elif k == 'P1' and s == '-': a, s = n * r * a, '-'
            else: return None
            d = 'D'
        elif d == 'Y' and ch[t] == 'keep': a = n + 1 + n * a if s == '+' else n * r * a
        else: a, s = flip(n, s, a)
        out.append((a, s, d))
    return out if d == 'D' else None
def traj_B(ns, Wv, kind, i=None):
    """kind: 'K0' D-start full chain; 'Ki' main flips + full killer at i; 'KL' main flips, no killer"""
    T = len(ns); L = T - 1; rho = lambda t: (Wv + 1) / (Wv - ns[t] + 1)
    full_end = lambda side, t0: (side if (L - 1 - t0) % 2 == 0 else ('-' if side == '+' else '+')) == '-'
    if kind == 'K0':
        b, s = (ns[0], '+') if full_end('+', 0) else (ns[0] * rho(0), '-'); d = 'D'
    else: b, s, d = ns[0] + 1, '+', 'Y'
    out = [(b, s, d)]
    for t in range(1, L):
        n = ns[t]; r = rho(t)
        if kind == 'Ki' and t == i:
            if s == '+':
                b, s = (n + n * b, '+') if full_end('+', t) else (n + n * b, '-')
            else:
                b, s = (n * b, '+') if full_end('+', t) else (n * r * b, '-')
            d = 'D'
        else: b, s = flip(n, s, b)
        out.append((b, s, d))
    return out
if __name__ == "__main__":
  pass
random.seed(int(sys.argv[1])) if __name__ == "__main__" else None; T = int(sys.argv[2]) if __name__ == "__main__" else 0; L = T - 1
stats = collections.defaultdict(lambda: [float('inf'), float('inf')])
for _ in (range(int(sys.argv[3])) if __name__ == '__main__' else []):
    ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 40) for _ in range(T)]
    Wv = max(forms(ns))
    for st in ("h", "l", "dh", "dl"):
        for ch in itertools.product(("flip", "keep"), repeat=L - 1):
            ch = (None,) + ch
            for kt in (range(1, L) if st in ("h", "l") else [-1]):
                for k in ("K6", "K4", "K3", "P1"):
                    if st in ("dh", "dl") and k != "K6": continue
                    O = traj_O(ns, Wv, st, ch, kt, k)
                    if O is None: continue
                    s0 = st == "l"
                    if st in ("l", "dh", "dl"): B = traj_B(ns, Wv, 'K0')
                    else:
                        full = O[-1][1] == '-'
                        B = traj_B(ns, Wv, 'Ki', kt) if full else traj_B(ns, Wv, 'KL')
                    for t in range(L):
                        (a, sa, da), (b, sb, db) = O[t], B[t]
                        key = (sa == sb, sa, sb, da, db)
                        stats[key][0] = min(stats[key][0], b - a); stats[key][1] = min(stats[key][1], b / a)
for key in (sorted(stats) if __name__ == '__main__' else []): print(key, "min b-a %.4f  min b/a %.4f" % tuple(stats[key]))
