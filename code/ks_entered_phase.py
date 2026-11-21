"""Entered part by phase comparison (reduced grammar).  Entered chain O_E: start h0 / l0 (Y) or eh0 = n0+1 / el0 =
max(1,(n0-1) rho0) (E at tier 0); Y moves (G, H flips; 26, P1 keeps) up to an entry at tier s in 1..L-1 (26E: h->eh
n+1+nh; 24: h->el n-1+nh; 23: l->eh 1+nl; P17: l->el rho(nl-1)); then E flips (GE: el->eh (n+1)x; HE: eh->el n+(n+1)x);
finals L4 (eh): n_L x + n_L - 1, L3 (el): n_L x - 1.  Claim: O_E <= O' (entry replaced by the Y move with the same target
side; E flips = Y flips), and O' (a Y chain with alive finals) is dominated as in Lemma 59: P1 at the dominant tier ->
K_{t*}; else start l0 / el0 -> K_0; else -> K_L.  Checks: pointwise O_E <= O', scaled invariant O' vs B, finals."""
import random, sys, itertools, collections
from ks_rule import forms
from ks_phase2 import traj_B
random.seed(int(sys.argv[1])); T = int(sys.argv[2]); L = T - 1; MODE = sys.argv[4] if len(sys.argv) > 4 else 'rand'
bad = collections.Counter(); tot = collections.Counter(); found = 0; worst = 9e9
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
    Wv = max(forms(ns)); X = Wv + 1; rho = lambda t: X / (X - ns[t])
    dom = [u for u in range(1, L) if Wv < ns[u] * (ns[u] + 1) - 1]
    if MODE == 'dom' and not dom: continue
    if len(dom) > 1: bad['two dominant'] += 1; continue
    ts = dom[0] if dom else None; found += 1
    for st in ("h", "l", "eh", "el"):
        sides = {"h": '+', "l": '-', "eh": '+', "el": '-'}
        a0 = {"h": ns[0] + 1, "l": ns[0] * rho(0), "eh": ns[0] + 1, "el": max(1, (ns[0] - 1) * rho(0))}[st]
        ap0 = {"h": ns[0] + 1, "l": ns[0] * rho(0), "eh": ns[0] + 1, "el": ns[0] * rho(0)}[st]
        entries = [None] if st in ("eh", "el") else range(1, L)
        for s in entries:
            for ch in itertools.product(("flip", "keep", "enterA", "enterB"), repeat=L - 1):
                ch = (None,) + ch
                ok = True
                for t in range(1, L):
                    if s is not None and t == s and not ch[t].startswith("enter"): ok = False
                    if (s is None or t != s) and ch[t].startswith("enter"): ok = False
                    if (s is None or t > s) and ch[t] == "keep": ok = False     # E: flips only
                if not ok: continue
                a, ap, sd, dm = a0, ap0, sides[st], ('E' if s is None else 'Y'); trajp = [(ap, sd)]; p1ts = False
                for t in range(1, L):
                    n = ns[t]; r = rho(t); c = ch[t]
                    if c == "flip":
                        a = (n + 1) * a if sd == '-' else n + (n + 1) * a; ap = (n + 1) * ap if sd == '-' else n + (n + 1) * ap
                        sd = '+' if sd == '-' else '-'
                    elif c == "keep":
                        if sd == '+': a, ap = n + 1 + n * a, n + 1 + n * ap
                        else:
                            a, ap = n * r * a, n * r * ap
                            if t == ts: p1ts = True
                    else:   # entry
                        if sd == '+':
                            if c == "enterA": a, ap = n + 1 + n * a, n + 1 + n * ap            # 26E vs 26
                            else: a, ap, sd = n - 1 + n * a, n + (n + 1) * ap, '-'            # 24 vs H
                        else:
                            if c == "enterA": a, ap, sd = 1 + n * a, (n + 1) * ap, '+'        # 23 vs G
                            else:
                                a, ap = r * (n * a - 1), n * r * ap                          # P17 vs P1
                                if t == ts: p1ts = True
                    tot['pointwise'] += 1
                    if a > ap * (1 + 1e-12): bad['pointwise'] += 1
                    trajp.append((ap, sd))
                p = ns[L]
                FE = p * a + p - 1 if sd == '+' else p * a - 1
                FP = p * ap + p - 1 if sd == '+' else p * ap - 1
                if p1ts: B = traj_B(ns, Wv, 'Ki', ts); kind = 'Kt*'; cs = lambda t: 1 if t < ts else (X - ns[ts]) / X
                elif st in ("l", "el"): B = traj_B(ns, Wv, 'K0'); kind = 'K0'; cs = lambda t: (X - ns[0]) / X
                else: B = traj_B(ns, Wv, 'KL'); kind = 'KL'; cs = lambda t: 1
                for t in range(L):
                    (x, sx), (b, sb, _) = trajp[t], B[t]; c = cs(t)
                    need = x if sx == sb else c * x + (1 if sb == '-' else 0)
                    tot[kind] += 1
                    if b < need - 1e-9 * max(1, x): bad[('inv', kind, sb, sx)] += 1
                b, sb, _ = B[-1]
                FB = (p * b + p - 1) if sb == '+' else ((p * b - 1) if kind == 'KL' else (p + 1) * b - 1)
                tot['finals'] += 1
                if FP > FB + 1e-9 or FE > FP + 1e-9 or FB > Wv + 1e-6: bad[('final', kind)] += 1
                worst = min(worst, (Wv - FE) / Wv)
print(f"T {T} {MODE}: sizes {found}; checks {dict(tot)}; bad {dict(bad)}; min (W - F_E)/W {worst:.3g}")
