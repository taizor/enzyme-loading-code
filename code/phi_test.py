"""Single-inequality form of (C): Phi_1(S(W)) <= W at W = W*_T, where Phi_1(S) = max over words of the sub-path tiers 1..T-1
started at value S (in place of n_1), and S(W) = (n1 + 1)(N_eff(W) - 1), N_eff = n0 (W + 1)/(W - n0 + 1)."""
import random, math, sys
from casc_grammar2 import words
F = {"f": lambda v, n: n * (v + 2), "g": lambda v, n: (n + 1) * v + 2 * n, "m": lambda v, n: (n + 1) * v, "f0": lambda v, n: n * v}
def K(w, ns):
    v = ns[0]; i = 1
    for c in w:
        if c == "d": v -= 1
        else: v = F[c](v, ns[i]); i += 1
    return v
def Wstar(ns):
    T = len(ns); best = max(K(w, ns) for w in words(T))
    if T % 2 == 0:
        Kr = K(("d", "m") + ("g", "m") * ((T - 2) // 2), ns); C = ns[0] ** 2 * math.prod(x + 1 for x in ns[1:])
        b = Kr + ns[0] - 1; c = C - Kr * (ns[0] - 1); best = max(best, (b + math.sqrt(b * b + 4 * c)) / 2)
    return best
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
T = int(sys.argv[1]); W1 = words(T - 1); worst = 0; ex = None
for tr in range(3000):
    ns = [random.randint(1, 12) for _ in range(T)]
    if random.random() < 0.3: ns[0] = random.randint(10, 60)
    W = Wstar(ns); n0, n1 = ns[0], ns[1]
    Neff = n0 * (W + 1) / (W - n0 + 1); S = (n1 + 1) * (Neff - 1)
    phi = max(max(K(w, [S] + ns[2:]) for w in W1 if w[0] != 'd'), max(K(w, [n1 * (Neff - 1)] + ns[2:]) for w in W1))
    if phi / W > worst: worst = phi / W; ex = (ns, W, phi)
print(f"T = {T}: max Phi_1(S(W*))/W* = {worst:.6f}", ex)
