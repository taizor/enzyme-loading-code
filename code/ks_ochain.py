"""Dead part in chain form.  Chains: main end M (= B_t + 1) or an O-chain (anomaly at s: s = 0 start l0 = n0 rho0,
s odd: 26 on M_{s-1}, s even >= 2: P1 on M_{s-1}; then Y carriers to i-1), a killer at i (K6, K4 from h; K3, P1 from l),
D carriers to L-1, final.  For each chain type, the threshold (smallest W with the chain safe, by bisection); report
which forms K_j dominate it at every sampled size (to guess an exchange rule)."""
import random, sys, collections
from ks_rule import forms
def chain_value(ns, Wv, s, i, killer):
    """returns (value at tier i as D-end, side 'dh'/'dl') or None if killer not applicable"""
    T = len(ns); rho = lambda t: (Wv + 1) / (Wv - ns[t] + 1)
    M = ns[0] + 1                     # main end at tier 0 is h (even)
    if s is None: x, side = None, None
    for t in range(0, i):
        if t > 0:
            n = ns[t]; M = (n + 1) * M if t % 2 == 0 else n + (n + 1) * M
    # build Y value at i-1
    if s is None: x = M; side = 'h' if (i - 1) % 2 == 0 else 'l'
    else:
        # anomaly at s produces the OTHER end at s
        if s == 0: x = ns[0] * rho(0); side = 'l'
        else:
            Ms = ns[0] + 1
            for t in range(1, s):
                n = ns[t]; Ms = (n + 1) * Ms if t % 2 == 0 else n + (n + 1) * Ms
            n = ns[s]
            if s % 2 == 1: x = n + 1 + n * Ms; side = 'h'        # 26 on main h_{s-1} (s-1 even: main h) -> h
            else: x = n * rho(s) * Ms; side = 'l'                # P1 on main l_{s-1} -> l
        for t in range(s + 1, i):
            n = ns[t]
            if side == 'h': x = n + (n + 1) * x; side = 'l'
            else: x = (n + 1) * x; side = 'h'
    n = ns[i]; r = rho(i)
    if side == 'h':
        if killer == 'K6': return n + n * x, 'dh'
        if killer == 'K4': return n + n * x, 'dl'
    else:
        if killer == 'K3': return n * x, 'dh'
        if killer == 'P1': return n * r * x, 'dl'
    return None
def safe(ns, Wv, v, side, i):
    L = len(ns) - 1
    for t in range(i + 1, L):
        n = ns[t]
        if side == 'dh': v = n + (n + 1) * v; side = 'dl'
        else: v = (n + 1) * v; side = 'dh'
    p = ns[L]
    return (p + 1) * v <= Wv + 1 + 1e-9 if side == 'dl' else p * v + p - 1 <= Wv + 1e-9
def thr(ns, s, i, killer):
    def ok(Wv):
        r = chain_value(ns, Wv, s, i, killer)
        return r is None or safe(ns, Wv, r[0], r[1], i)
    lo, hi = 1.0, 2.0 * max(forms(ns)) + 10
    if not ok(hi): return None
    for _ in range(60):
        m = (lo + hi) / 2
        if ok(m): hi = m
        else: lo = m
    return hi
random.seed(int(sys.argv[1])); dom = collections.defaultdict(lambda: None); worst = collections.defaultdict(float)
T = int(sys.argv[3])
for _ in range(int(sys.argv[2])):
    ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 40) for _ in range(T)]; F = forms(ns); L = T - 1
    for s in [None] + list(range(0, L - 1)):
        for i in range((s + 1) if s is not None else 1, L):
            for k in ('K6', 'K4', 'K3', 'P1'):
                r = chain_value(ns, max(F), s, i, k)
                if r is None: continue
                th = thr(ns, s, i, k)
                if th is None: continue
                key = (s, i, k); okj = {j for j in range(T) if F[j] >= th * (1 - 1e-9)}
                dom[key] = okj if dom[key] is None else dom[key] & okj
                worst[key] = max(worst[key], th / max(F))
for key in sorted(dom, key=lambda k: (-1 if k[0] is None else k[0], k[1], k[2])):
    print(key, "dominating forms:", sorted(dom[key]), " max th/maxK:", round(worst[key], 4))
print("---- hypothesis: every chain is dominated by K_s, K_i or K_L")
bad = [k for k in dom if not ({k[1], T - 1} | ({k[0]} if k[0] is not None else set())) & dom[k]]
print("violations:", bad)
def full(i, k):
    tgt = {'K6': 'dh', 'K4': 'dl', 'K3': 'dh', 'P1': 'dl'}[k]; flips = (T - 2 - i) % 2
    end = tgt if flips == 0 else ('dl' if tgt == 'dh' else 'dh')
    return end == 'dl'
bad2 = []
for k, v in dom.items():
    s, i, kl = k
    want = 0 if s == 0 else (i if full(i, kl) else T - 1)
    if want not in v: bad2.append((k, sorted(v)))
print("precise assignment (s=0 -> K_0; full killer -> K_i; else K_L) violations:", bad2)
