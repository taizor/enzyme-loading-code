"""INDEPENDENT exact re-implementation (fractions) of the assignment of Lemma 59 / Corollary 60 (no code shared with
ks_phase*.py).  Chains: starts h, l, dh, dl; at tiers 1..L-1 Y moves (flip, keep), one optional killer (K6, K4, K3, P1k)
into D, D flips; dead finals (in D) or alive finals L3/L4 (no killer).  Entered chains: checked <= their Y majorant.
Assignment, scaled invariant (in phase b >= a; B+,O-: b >= c a; B-,O+: b >= c a + 1) and finals F_O <= F_B <= W.
W = max K (rational, rounded up) times a factor f."""
import random, sys, itertools, math
from fractions import Fraction as Fr
from ks_rule import forms
def flip(n, s, x): return ((n + 1) * x, '+') if s == '-' else (n + (n + 1) * x, '-')
def run_checks(ns, W):
    T = len(ns); L = T - 1; X = W + 1; rho = [X / (X - n) for n in ns]; p = ns[L]
    dom = [u for u in range(1, L) if W < ns[u] * (ns[u] + 1) - 1]
    assert len([u for u in range(T) if W < ns[u] * (ns[u] + 1) - 1]) <= 1
    ts = dom[0] if dom else None
    def full_side(t):   # side after tier t that ends on - at L-1 under flips
        return '-' if (L - 1 - t) % 2 == 0 else '+'
    def killer(n, r, s, tgt, x):
        if s == '+': return n + n * x
        return n * x if tgt == '+' else n * r * x
    def chainB(kind, i=None):
        if kind == 'K0':
            s = full_side(0); x = Fr(ns[0]) if s == '+' else ns[0] * rho[0]
        else: x, s = Fr(ns[0] + 1), '+'
        out = [(x, s)]
        for t in range(1, L):
            if kind == 'Ki' and t == i:
                tgt = full_side(t); x = killer(ns[t], rho[t], s, tgt, x); s = tgt
            else: x, s = flip(ns[t], s, x)
            out.append((x, s))
        x, s = out[-1]
        if kind == 'KL': F = p * x - 1 if s == '-' else p * x + p - 1
        else:
            assert s == '-'; F = (p + 1) * x - 1
        return out, F
    Bc = {}
    def getB(kind, i=None):
        if (kind, i) not in Bc: Bc[(kind, i)] = chainB(kind, i)
        return Bc[(kind, i)]
    for kind, i in [('K0', None), ('KL', None)] + [('Ki', i) for i in range(1, L)]:
        assert getB(kind, i)[1] <= W, (ns, kind, i)
    nviol = nchk = 0
    starts = {"h": (Fr(ns[0] + 1), '+', 'Y'), "l": (ns[0] * rho[0], '-', 'Y'), "dh": (Fr(ns[0]), '+', 'D'), "dl": (ns[0] * rho[0], '-', 'D')}
    for st, (x0, s0, d0) in starts.items():
        for mv in itertools.product(("flip", "keep", "kill"), repeat=L - 1):
            if mv.count("kill") > (0 if d0 == 'D' else 1): continue
            if d0 == 'D' and "keep" in mv: continue
            if d0 == 'Y' and "kill" in mv and "keep" in mv[mv.index("kill"):]: continue
            for tgt_choice in (("+", "-") if "kill" in mv else (None,)):
                x, s, d = x0, s0, d0; traj = [(x, s)]; p1ts = False; ki = None; okc = True
                for t in range(1, L):
                    n, r, m = ns[t], rho[t], mv[t - 1]
                    if m == "flip": x, s = flip(n, s, x)
                    elif m == "keep":
                        if s == '+': x = n + 1 + n * x
                        else:
                            x = n * r * x
                            if t == ts: p1ts = True
                    else:
                        if s == '-' and tgt_choice == '-' and t == ts: p1ts = True
                        x = killer(n, r, s, tgt_choice, x); s = tgt_choice; d = 'D'; ki = t
                    traj.append((x, s))
                dead = d == 'D'
                if dead: FO = (p + 1) * x - 1 if s == '-' else p * x + p - 1
                else: FO = p * x - 1 if s == '-' else p * x + p - 1
                if p1ts: kind, i = 'Ki', ts; cf = lambda t: Fr(1) if t < ts else 1 / rho[ts]
                elif st in ("l", "dl"): kind, i = 'K0', None; cf = lambda t: 1 / rho[0]
                elif st == "dh": kind, i = ('K0', None) if T % 2 else ('KL', None); cf = lambda t: Fr(1)
                elif dead and ki is not None and s == full_side(L - 1) and traj[ki][1] == full_side(ki): kind, i = 'Ki', ki; cf = lambda t: Fr(1)
                else: kind, i = 'KL', None; cf = lambda t: Fr(1)
                B, FB = getB(kind, i)
                for t in range(L):
                    (a, sa), (b, sb) = traj[t], B[t]; c = cf(t); nchk += 1
                    need = a if sa == sb else (c * a + (1 if sb == '-' else 0))
                    if b < need: nviol += 1; print("  INV", ns, st, mv, tgt_choice, kind, i, t, float(b - need))
                nchk += 1
                if FO > FB: nviol += 1; print("  FIN", ns, st, mv, tgt_choice, kind, i, float(FO - FB))
    return nviol, nchk
if __name__ == "__main__":
    random.seed(int(sys.argv[1])); T = int(sys.argv[2]); cnt = int(sys.argv[3]); mode = sys.argv[4]; f = Fr(sys.argv[5])
    V = C = 0; used = 0
    while used < cnt:
        t0 = random.randint(1, T - 2); ns = [random.randint(1, 3) for _ in range(T)]
        if mode == 'dom': ns[t0] = random.randint(10, 300)
        elif mode == 'band':
            Pr = math.prod(ns[u] + 1 for u in range(T) if u != t0); ns[t0] = max(1, Pr - 1 + random.randint(-3, 40))
        elif mode == 'edge': ns[random.choice([0, T - 1])] = random.randint(10, 300)
        else: ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 30) for _ in range(T)]
        Mk = max(forms(ns)); W = Fr(math.ceil(Mk * 10**9) + 1000, 10**9) * f
        if mode == 'dom' and not any(W < ns[u] * (ns[u] + 1) - 1 for u in range(1, T - 1)): continue
        used += 1; v, c = run_checks(ns, W); V += v; C += c
    print(f"T = {T} {mode} W = {f} max K: sizes {used}, checks {C}, violations {V}")
