# Lemma 135 (Lemma C') proof check with the ACTUAL extra (term formula of lemC.py), exact integers.
# Checks at every tier s: recursions (scaled / jump lower bounds), Phi = extra - (X-eps+1)/4 >= 0,
# Psi = Phi - (eps - gamma) >= 0, and in the hard step (eps jumps, gamma scaled) the structural facts used in the proof.
import random, math
from fractions import Fraction as Fr
def run(ns, c):
    T = len(ns) - 1; pr = lambda a, b: math.prod(ns[u] + 1 for u in range(a, b + 1))
    Xl = [1]; Zl = [0]
    for s in range(T + 1): Xl.append((ns[s] + 1) * Xl[-1] + (ns[s] if s % 2 else 0)); Zl.append((ns[s] + 1) * Zl[-1] + (0 if s % 2 else ns[s]))
    Xm = lambda k: Xl[k + 1]; Zm = lambda k: Zl[k + 1]
    prev = None
    for t in range(T + 1):
        Tb = [Xm(u - 1) * pr(u + 1, t) for u in range(t + 1)]
        Ts = [Tb[u] + sum((ns[i] if i % 2 else -ns[i]) * pr(i + 1, t) for i in range(u + 1, t + 1)) for u in range(t + 1)]
        g, e = min(Tb), min(Ts); X, Z = Xm(t), Zm(t)
        term = lambda u: ns[u] * pr(u + 1, t) * ((c + 1) * (Xm(u - 1) + (u % 2)) + Zm(u - 1) + (1 - u % 2)) + sum(ns[i] * pr(i + 1, t) * ((c + 1) if i % 2 == 0 else 1) for i in range(u + 1, t + 1))
        ex = max(term(u) for u in range(t + 1)) - (c + 1) * (X - e)
        Phi = Fr(ex) - Fr(X - e + 1, 4); Psi = Phi - (e - g)
        assert Phi >= 0 and Psi >= 0, (ns, c, t)
        if t == 0: assert ex >= ns[0]
        else:
            n = ns[t]; odd = t % 2; Xp, Zp, ep, gp, exp_ = prev
            esc = (n + 1) * ep + (n if odd else -n)
            assert e == min(Xp, esc) and g == min(Xp, (n + 1) * gp)
            if esc <= Xp: assert ex >= (n + 1) * exp_ + (n if odd else 0)
            if esc >= Xp: assert ex >= n * (Zp + (0 if odd else 1))
            assert 4 * Zp - Xp >= 2
            if n == 1 and t >= 2: assert esc <= Xp           # no jump with n = 1 after tier 1
            if esc > Xp and (n + 1) * gp <= Xp:              # the hard step
                Pi = pr(0, t - 1); P0 = pr(1, t - 1); beta = Zp - Pi + P0
                assert beta >= 0 and 2 * P0 <= Pi and Xp == Pi + P0 - 1 - beta
                Tbp = [Xm(u - 1) * pr(u + 1, t - 1) for u in range(t)]
                for ts in [u for u in range(t) if Tbp[u] == gp]:
                    assert ts % 2 == 0
                    if ts >= 2:
                        N = ns[ts + 1] * pr(ts + 2, t)
                        assert Xp + 1 <= (n + 1) * gp + N and 5 * N <= (n + 1) * gp
        prev = (X, Z, e, g, ex)
random.seed(43); k = 0
for _ in range(40000):
    T = random.randint(0, 8); ns = [random.choice([1, 1, 1, 2, 2, 3, 5, 11, 30, 100, 1000]) for _ in range(T + 1)]
    for c in (0, 1, 3, 50):
        run(ns, c); k += 1
print("all assertions passed on", k, "prefix/c pairs")
