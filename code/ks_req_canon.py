"""Backward requirements on the Y ends (dead part) with the FULL candidate grammar vs the minimum over CANONICAL
continuations only (Y alternates G/H, one killer at some later tier j, then D alternates Gd/Hd to the end).
If they agree at every tier, the dead part reduces to one-step exchange inequalities."""
import random, sys
from ks_rule import forms
def run(ns, Wv):
    T = len(ns); L = T - 1; rho = lambda t: (Wv + 1) / (Wv - ns[t] + 1); inf = float("inf")
    # D requirements (exact = canonical, 8d dominated): al[t] for dh_t, be[t] for dl_t
    al, be = {}, {}
    al[L - 1] = (Wv - ns[L] + 1) / ns[L]; be[L - 1] = (Wv + 1) / (ns[L] + 1)
    for t in range(L - 1, 0, -1):
        n = ns[t]; r = rho(t)
        be[t - 1] = al[t] / (n + 1); al[t - 1] = min((be[t] - n) / (n + 1), be[t] / r - n)
    # full Y requirements ga (h), de (l)
    ga, de = {L - 1: inf}, {L - 1: inf}
    gc, dc = {L - 1: inf}, {L - 1: inf}          # canonical
    for t in range(L - 1, 0, -1):
        n = ns[t]; r = rho(t); a, b = al[t], be[t]
        kh = min(a / (n * r), a / n - 1, b / n - 1); kl = min(a / n, b / (n * r))      # killers at t: Q1, K6, K4 / K3, P1
        ga[t - 1] = min(kh, (ga[t] - n - 1) / n, (ga[t] / r - 1) / n, (de[t] - n) / (n + 1), de[t] / r - n)
        de[t - 1] = min(kl, ga[t] / (n + 1), de[t] / (n * r))
        gc[t - 1] = min(kh, (dc[t] - n) / (n + 1))          # H: h -> l
        dc[t - 1] = min(kl, gc[t] / (n + 1))                # G: l -> h
    bad = [(t, ga[t], gc[t], de[t], dc[t]) for t in range(L) if abs(ga[t] - gc[t]) > 1e-9 * max(1, abs(gc[t])) or abs(de[t] - dc[t]) > 1e-9 * max(1, abs(dc[t]))]
    return bad
random.seed(int(sys.argv[1])); nb = 0; tot = 0
for _ in range(int(sys.argv[2])):
    T = random.randint(4, 9); ns = [random.randint(1, 6) if random.random() < .75 else random.randint(1, 40) for _ in range(T)]
    for f in (1.0, 1.5, 4.0):
        Wv = max(forms(ns)) * f; b = run(ns, Wv); tot += 1
        if b:
            nb += 1
            if nb <= 8: print(ns, f, [(t, round(x, 3), round(y, 3), round(z, 3), round(w, 3)) for t, x, y, z, w in b[:3]])
print("cases", tot, "with non-canonical minimum", nb)
