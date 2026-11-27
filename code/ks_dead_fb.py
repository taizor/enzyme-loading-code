"""Dead part: forward ends (h, l, dh, dl) vs backward requirements (gamma, delta, alpha, beta) at W = max K (float),
with the active candidate at each tier.  Usage: ks_dead_fb.py n0,n1,...  [W]"""
import sys
from ks_rule import forms
ns = [int(x) for x in sys.argv[1].split(",")]; L = len(ns) - 1; Wv = float(sys.argv[2]) if len(sys.argv) > 2 else max(forms(ns))
rho = lambda m: (Wv + 1) / (Wv - m + 1); n0 = ns[0]
F = {0: dict(h=(n0 + 1, 'F6'), l=(n0 * rho(n0), 'F1'), dh=(n0, 'F2'), dl=(n0 * rho(n0), 'F1'))}
for t in range(1, L):
    m = ns[t]; r = rho(m); p = F[t - 1]; h, l, dh, dl = p['h'][0], p['l'][0], p['dh'][0], p['dl'][0]
    F[t] = dict(h=max(((m + 1) * l, 'G'), (m + 1 + m * h, '26'), (r * (1 + m * h), '17')),
                l=max((m + (m + 1) * h, 'H'), (m * r * l, 'P1'), (r * (m + h), '8')),
                dh=max(((m + 1) * dl, 'Gd'), (m * r * h, 'Q1'), (m * l, 'K3'), (m + m * h, 'K6')),
                dl=max((m + (m + 1) * dh, 'Hd'), (m * r * l, 'P1'), (m + m * h, 'K4'), (r * (m + dh), '8d')))
inf = float('inf'); nL = ns[L]
B = {L - 1: dict(al=((Wv - nL + 1) / nL, 'L4'), be=((Wv + 1) / (nL + 1), 'L7'), ga=(inf, '-'), de=(inf, '-'))}
for t in range(L - 1, 0, -1):
    m = ns[t]; r = rho(m); q = B[t]; al, be, ga, de = q['al'][0], q['be'][0], q['ga'][0], q['de'][0]
    B[t - 1] = dict(al=min(((be - m) / (m + 1), 'Hd'), (be / r - m, '8d')), be=(al / (m + 1), 'Gd'),
                    ga=min((al / (m * r), 'Q1'), (al / m - 1, 'K6'), (be / m - 1, 'K4'), ((ga - m - 1) / m, '26'), ((ga / r - 1) / m, '17'), ((de - m) / (m + 1), 'H'), (de / r - m, '8')),
                    de=min((al / m, 'K3'), (be / (m * r), 'P1'), (ga / (m + 1), 'G'), (de / (m * r), 'P1y')))
print(ns, "W =", Wv)
for t in range(L):
    f, b = F[t], B[t]
    row = []
    for fk, bk in (('h', 'ga'), ('l', 'de'), ('dh', 'al'), ('dl', 'be')):
        sl = b[bk][0] - f[fk][0]
        row.append(f"{fk} {f[fk][0]:9.2f}[{f[fk][1]:>3}] <= {b[bk][0]:9.2f}[{b[bk][1]:>3}] slack {sl:8.2f}")
    print(f" t={t}: " + " | ".join(row))
