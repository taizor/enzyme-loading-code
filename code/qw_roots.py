"""R_T-type left vector (W-n0+1)[1, -N_eff, 0, 0], N_eff = n0(W+1)/(W-n0+1): the chain is an X-start chain at start N_eff,
safe when W >= K_w(N_eff) for all words w, i.e. Q_w(W) = (W - gamma_w)(W - n0 + 1) - alpha_w n0 (W + 1) >= 0 where
K_w(N) = alpha_w N + gamma_w.  Test: largest root of Q_w <= W*_T (words, and R_T for even T) at random sizes."""
import random, math
from casc_grammar2 import words
random.seed(7)
def Kw(w, ns):
    v = ns[0]; i = 1
    for x in w:
        if x == "d": v -= 1
        else:
            n = ns[i]; i += 1; v = {"f": n * (v + 2), "g": (n + 1) * v + 2 * n, "m": (n + 1) * v, "f0": n * v}[x]
    return v
worst = 0; who = None
for T in range(2, 9):
    WS = words(T)
    for tr in range(3000):
        ns = [random.randint(1, 12) for _ in range(T)]
        Wst = max(Kw(w, ns) for w in WS)
        if T % 2 == 0:
            w0 = ("d", "m") + ("g", "m") * ((T - 2) // 2); Kr = Kw(w0, ns); C = ns[0] ** 2 * math.prod(x + 1 for x in ns[1:])
            b = Kr + ns[0] - 1; c = C - Kr * (ns[0] - 1); Wst = max(Wst, (b + math.sqrt(b * b + 4 * c)) / 2)
        n0 = ns[0]
        for w in WS:
            if w[0] == 'd': continue
            a1 = Kw(w, [n0 + 1] + ns[1:]) - Kw(w, ns); gam = Kw(w, ns) - a1 * n0
            # (W - gam)(W - n0 + 1) - a1 n0 (W + 1) = W^2 - B W - C
            B = gam + n0 - 1 + a1 * n0; Cc = -gam * (n0 - 1) + a1 * n0 - 0  # careful sign
            Cc = a1 * n0 - gam * (n0 - 1)
            r = (B + math.sqrt(B * B + 4 * Cc)) / 2 if B * B + 4 * Cc >= 0 else -1e9
            if r / Wst > worst: worst = r / Wst; who = (T, ns, " ".join(w))
print("max root(Q_w)/W*_T =", worst, who)
